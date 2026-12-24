"""Make the linked reading copy from the ten standalone PDFs."""
from pathlib import Path
import fitz
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "output" / "pdf"
TMP = ROOT / "tmp" / "pdfs"
REPO = "https://github.com/PrincipiaMathOrg/collatz-selected-results"
INK, SEA, GREY, RULE = map(HexColor, ("#172B40", "#006B63", "#485C70", "#BBD0D0"))
TEASERS = [
    "One relation among overlapping shifts forces the first two columns to agree.",
    "Rotating a parity word converts a local discrepancy into a denominator bound.",
    "Two time bounds distinguish unbounded orbits from additional cycles.",
    "Primitive words with three runs can lose over a quarter of the digits.",
    "Along a path of distinct states, nested return words have bounded length.",
    "Two affine trajectories meet at a common time on an entire residue class.",
    "If the conjecture fails, the affine columns are independent over every field.",
    "On a nontrivial cycle, return coding cannot produce a symbol occurring once.",
    "Two substitutions preserve boundedness while reducing the starting value.",
    "Almost every exponent in each fixed progression admits two smaller starts.",
]


def main(portfolio=False):
    if portfolio:
        papers = sorted((ROOT / "candidates").glob("[A-J]-*.pdf"))
        teasers = [TEASERS[7], "Two bounds treat a fixed number of runs and a growing number of pieces.",
                   TEASERS[2],TEASERS[4],TEASERS[8],
                   "Explicit bounds on meeting times and the proportion of exceptional inputs.",
                   TEASERS[6],TEASERS[0],
                   "Two modifications of the map illustrate the role of the odd increment.",
                   "Changing the increment or one transition exposes hidden hypotheses."]
    else:
        papers = sorted(OUT.glob("[0-9][0-9]-*.pdf"))
        teasers = TEASERS
    if len(papers) != len(TEASERS):
        raise RuntimeError("Build all ten papers first.")
    TMP.mkdir(parents=True, exist_ok=True)
    cover = TMP / "contents.pdf"
    c = canvas.Canvas(str(cover), pagesize=(612, 792), invariant=True)
    c.setTitle("Selected Collatz results")

    def line(x, y, string, font="Helvetica", size=11, color=INK, width=460):
        if c.stringWidth(string, font, size) > width:
            raise RuntimeError(string)
        c.setFillColor(color)
        c.setFont(font, size)
        c.drawString(x, y, string)

    line(62, 734, "PRINCIPIA MATH PROJECT     /     RESEARCH DRAFTS", "Helvetica-Bold", 9, SEA)
    line(456, 734, "23 December 2026", "Helvetica", 10, GREY)
    c.setStrokeColor(SEA)
    c.line(62, 722, 550, 722)
    line(62, 669, "Selected Collatz results", "Times-Bold", 37)
    line(62, 642, "Ten papers on orbit labels, rational cycles and parity words", "Helvetica", 14, GREY)
    line(62, 606, "The Collatz conjecture remains open. Each paper states what its argument proves", size=11.5)
    line(62, 590, "and what would still be needed to exclude cycles or escape.", size=11.5)
    line(62, 546, "CONTENTS", "Helvetica-Bold", 9, SEA)
    line(520, 546, "PAGE", "Helvetica-Bold", 9, GREY)
    offset = 1
    links = []
    toc = [[1, "Contents", 1]]
    for i, (path, teaser) in enumerate(zip(papers, teasers)):
        with fitz.open(path) as doc:
            title = doc.metadata["title"]
            y = 516 - i * 44
            label = path.stem.split('-')[0]
            line(62, y, label, "Helvetica-Bold", 11, SEA)
            line(94, y, title, "Helvetica-Bold", 10.6 if portfolio else 11.15, INK, 425)
            line(94, y - 16, teaser, "Helvetica", 10.2, GREY, 437)
            line(528, y, f"{offset+1:02d}", "Helvetica", 11, SEA)
            c.setStrokeColor(RULE)
            c.setLineWidth(.5)
            c.line(62, y - 24, 550, y - 24)
            links.append((fitz.Rect(58, 792-y-14, 550, 792-y+26), offset))
            toc.append([1, f"{label}   {title}", offset+1])
            offset += len(doc)
    line(62, 66, "Pages at right refer to this volume. Each paper keeps its own numbering.", size=10, color=GREY)
    line(62, 46, "Source files and contributions on GitHub", "Helvetica-Bold", 10, SEA)
    c.linkURL(REPO + "/tree/paper-review-dec23", (60, 40, 340, 57), relative=0)
    c.save()

    with fitz.open(cover) as result:
        for f in papers:
            with fitz.open(f) as paper:
                base = len(result)
                result.insert_pdf(paper)
                # Separate TeX jobs reuse the same named destinations. Resolve
                # each to its own page before moving to the next manuscript.
                for page in paper:
                    target = result[base + page.number]
                    for link in page.get_links():
                        if link["kind"] != fitz.LINK_NAMED:
                            continue
                        pos = link["to"]
                        dest = paper[link["page"]]
                        target.insert_link({"kind": fitz.LINK_GOTO, "from": link["from"],
                                            "page": base + link["page"],
                                            "to": fitz.Point(pos.x, dest.rect.height - pos.y)})
        result.set_toc(toc)
        result.set_metadata({"title": "Selected Collatz results", "author": "Principia Math Project"})
        index = result[0]
        for rect, start in links:
            index.insert_link({"kind": fitz.LINK_GOTO, "from": rect, "page": start, "to": fitz.Point(0, 0)})
        target = "project-portfolio.pdf" if portfolio else "selected-collatz-results.pdf"
        result.save(OUT / target, garbage=4, deflate=True, no_new_id=True)
        print(f"Compiled {len(result)} pages.")


if __name__ == "__main__":
    main()
    main(True)
