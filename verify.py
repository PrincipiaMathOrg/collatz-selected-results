"""Check the reading copy, local references, scores and the exact finite lemmas.

Run only on trusted manuscripts. The two verbatim Python extracts in Papers
05 and 08 are executed as printed, with no external libraries.
"""
from decimal import Decimal as D, ROUND_HALF_UP
from pathlib import Path
import re
import subprocess
import sys

import fitz
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "output" / "pdf"


def require(test, message):
    if not test:
        raise ValueError(message)


def verify_links_and_scores():
    for md in [*ROOT.glob("*.md"), *(ROOT / "reviews").glob("*.md")]:
        text = md.read_text(encoding="utf-8")
        for dest in re.findall(r"\]\(([^)]+)\)", text):
            if dest.startswith("https://"):
                continue
            path, _, anchor = dest.partition("#")
            target = (md.parent / path).resolve() if path else md
            require(target.is_relative_to(ROOT) and target.exists(), f"{md.name} -> {dest}")
            if anchor and target.suffix == ".md":
                linked = target.read_text(encoding="utf-8")
                headers = [re.sub(r"[^\w -]", "", s.lower()).replace(" ", "-")
                           for s in re.findall(r"^#+ (.+)$", linked, re.M)]
                require(anchor in headers or f'id="{anchor}"' in linked, dest)
    primary, provisional = [], []
    for line in (ROOT / "RANKINGS.md").read_text(encoding="utf-8").splitlines():
        if not line.startswith("| "):
            continue
        cells = [s.strip().strip("*") for s in line[1:-1].split("|")]
        if cells[0] in ("Rank", "Result"):
            continue
        scores = list(map(D, cells[-7:-2]))
        require(all(1 <= s <= 10 for s in scores), line)
        o, surprise, *utility = scores
        score = ((o + surprise + 2 * max(utility)) / 4).quantize(D(".01"), rounding=ROUND_HALF_UP)
        require(score == D(cells[-2]), line)
        if len(cells) == 9:
            require(int(cells[0].rstrip("=")) == 1 + sum(s > score for s in primary), line)
            primary.append(score)
        else:
            provisional.append(score)
    require(len(primary) == 13 and len(provisional) == 3, "Ranking coverage")
    require(primary == sorted(primary, reverse=True), "Ranking order")
    print("Local links and 16 scores passed.")


def verify_volume(portfolio=False):
    pdfs = sorted((ROOT / "candidates").glob("[A-J]-*.pdf")) if portfolio else sorted(OUT.glob("[0-9][0-9]-*.pdf"))
    require(len(pdfs) == 10, "Expected ten papers")
    volume = fitz.open(OUT / ("project-portfolio.pdf" if portfolio else "selected-collatz-results.pdf"))
    require(volume.metadata["author"] == "Principia Math Project","Byline")
    offset = 1
    starts = []
    for file in pdfs:
        starts.append(offset)
        paper = fitz.open(file)
        source = ROOT / "papers" / file.with_suffix(".tex").name
        title = PdfReader(file).metadata.title
        if portfolio:
            import zipfile
            with zipfile.ZipFile(file.with_suffix(".zip")) as archive:
                proof = archive.read("main.tex").decode()
        else:
            proof = source.read_text(encoding="utf-8")
        require(title and title in proof, file.name)
        for page in paper:
            copy = volume[offset + page.number]
            for original in [page, copy]:
                require(len(original.get_text()) > 500, f"Short page in {file}")
                require("??" not in original.get_text(), f"Unresolved reference in {file}")
            require(page.get_pixmap().digest == copy.get_pixmap().digest, f"Page changed in {file}")
            links = page.get_links()
            dests = copy.get_links()
            require(len(links) == len(dests), f"Missing link in {file}")
            require(sorted(l["uri"] for l in links if "uri" in l)
                    == sorted(l["uri"] for l in dests if "uri" in l), f"Source links in {file}")
            require(sorted(offset + l["page"] for l in links if "page" in l)
                    == sorted(l["page"] for l in dests if "page" in l), f"Page links in {file}")
        offset += len(paper)
        paper.close()
    require(offset == len(volume), "Volume length")
    require(starts == [l["page"] for l in volume[0].get_links() if "page" in l], "Contents")
    require(starts == [row[2]-1 for row in volume.get_toc()[1:]], "Bookmarks")
    print(f"Ten papers and {offset} pages with matching links and rendering passed.")
    volume.close()


def check_examples():
    require(2**600 > 52*200**2*(1+1200*(30*200**2)**14), "Paper 02 threshold")
    require(201**30 < 2*200**30, "Paper 02 growth comparison")
    require(100**5 < 2**8 * 33**5, "Paper 03 deadline")
    counts = []
    for y in range(1, 32, 2):
        for i in range(50):
            if y == 1:
                counts.append(i)
                break
            y = 3*y + 1
            while y % 2 == 0:
                y //= 2
    require(counts == [0,2,1,5,6,4,2,5,3,6,1,4,7,41,5,39], "Paper 03 small orbits")
    print("Integer comparisons and small-orbit counts passed.")


def check_extract(filename, expected):
    tex = (ROOT / "papers" / filename).read_text(encoding="utf-8")
    code, = re.findall(r"\\begin{verbatim}\n(.*?)\\end{verbatim}", tex, re.S)
    output = subprocess.check_output([sys.executable, "-I", "-c", code], text=True, timeout=120)
    require(output.strip() == expected, output)
    print(filename, output.strip(), sep="\n")


if __name__ == "__main__":
    verify_links_and_scores()
    verify_volume()
    verify_volume(True)
    check_examples()
    check_extract("05-escape.tex", "377 0")
    check_extract("08-return-coding.tex", "179 (27155, 253, 401)\nAll odd starts through 27155 reach 1.")
    for check in [ROOT / "check_signed.py", *sorted((ROOT / "checks").glob("*.py"))]:
        flags = ["-P"] if check.name == "packages.py" and sys.version_info >= (3,11) else ([] if check.name == "packages.py" else ["-I"])
        subprocess.run([sys.executable, *flags, str(check)], check=True)
