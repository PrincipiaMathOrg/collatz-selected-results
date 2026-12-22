"""Compile the selected manuscripts twice, rejecting unresolved references and overflow."""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PAPERS = ROOT / "papers"
OUT = ROOT / "output" / "pdf"
WORK = ROOT / "tmp" / "pdfs"


def compile_paper(engine, paper):
    dest = WORK / paper.stem
    dest.mkdir(parents=True, exist_ok=True)
    command = [*engine, "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode",
               "-file-line-error", "-output-directory=" + str(dest), paper.name]
    for _ in range(2):
        job = subprocess.run(command, cwd=PAPERS, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if job.returncode:
            sys.stdout.buffer.write(job.stdout[-2700:])
            raise SystemExit(job.returncode)
    log = (dest / paper.with_suffix(".log").name).read_text(encoding="utf-8", errors="replace")
    warnings = [line for line in log.splitlines()
                if re.search(r"Overfull \\[hv]box|(?:LaTeX|Package \S+|Class \S+) Warning:", line)
                and "Package epstopdf Warning" not in line]
    if warnings:
        raise SystemExit(paper.name + "\n" + "\n".join(warnings))
    pdf = dest / paper.with_suffix(".pdf").name
    if not pdf.read_bytes().startswith(b"%PDF-"):
        raise SystemExit(f"Invalid file {pdf}")
    OUT.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(pdf, OUT / pdf.name)
    print("Built", pdf.name, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("numbers", type=int, nargs="*")
    args = parser.parse_args()
    files = {int(p.name[:2]): p for p in sorted(PAPERS.glob("[0-9][0-9]-*.tex"))}
    chosen = args.numbers or sorted(files)
    if not chosen or any(i not in files for i in chosen):
        parser.error("Available numbers are " + ", ".join(map(str, files)))
    exe = shutil.which("pdflatex")
    if not exe and os.name == "nt":
        exe = shutil.which(str(Path(os.environ["LOCALAPPDATA"]) / "Programs/MiKTeX/miktex/bin/x64/pdflatex.exe"))
    if not exe:
        parser.error("Install pdfLaTeX with the packages listed in papers/selection.sty.")
    engine = [exe]
    if b"miktex" in subprocess.check_output([exe, "--version"]).lower():
        engine.append("-disable-installer")
    for number in chosen:
        compile_paper(engine, files[number])


if __name__ == "__main__":
    main()
