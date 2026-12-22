"""Make the linked reading copy from the eight standalone PDFs."""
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
    "Two deadlines distinguish an escaping path from an additional cycle.",
    "Two valleys allow little cancellation. Three can lose a quarter of the digits.",
    "A nonrepeating path limits the size of nested return words.",
    "One binary progression makes two affine trajectories meet at the same time.",
    "One hypothetical counterexample forces independence over every field.",
    "A determinant rules out cycles that reduce to a symbol occurring only once.",
]


def main():
    papers = sorted(OUT.glob("[0-9][0-9]-*.pdf"))
    if len(papers) != len(TEASERS):
        raise RuntimeError("Build all eight papers first.")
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

    line(62, 734, "PRINCIPIA MATH     /     RESEARCH DRAFTS", "Helvetica-Bold", 9, SEA)
    line(456, 734, "22 December 2026", "Helvetica", 10, GREY)
    c.setStrokeColor(SEA)
    c.line(62, 722, 550, 722)
    line(62, 669, "Selected Collatz results", "Times-Bold", 37)
    line(62, 642, "Eight papers on orbit labels, rational cycles and parity words", "Helvetica", 14, GREY)
    line(62, 606, "The Collatz conjecture remains open. Each paper states what its argument proves", size=11.5)
    line(62, 590, "and what would still be needed to exclude cycles or escape.", size=11.5)
    line(62, 546, "CONTENTS", "Helvetica-Bold", 9, SEA)
    line(520, 546, "PAGE", "Helvetica-Bold", 9, GREY)
    offset = 1
    links = []
    toc = [[1, "Contents", 1]]
    for i, (path, teaser) in enumerate(zip(papers, TEASERS)):
        with fitz.open(path) as doc:
            title = doc.metadata["title"]
            y = 514 - i * 55
            line(62, y, f"{i+1:02d}", "Helvetica-Bold", 11, SEA)
            line(94, y, title, "Helvetica-Bold", 11.15, INK, 425)
            line(94, y - 16, teaser, "Helvetica", 10.2, GREY, 437)
            line(528, y, f"{offset+1:02d}", "Helvetica", 11, SEA)
            c.setStrokeColor(RULE)
            c.setLineWidth(.5)
            c.line(62, y - 30, 550, y - 30)
            links.append((fitz.Rect(58, 792-y-14, 550, 792-y+26), offset))
            toc.append([1, f"{i+1:02d}   {title}", offset+1])
            offset += len(doc)
    line(62, 66, "Pages at right refer to this volume. Each paper keeps its own numbering.", size=10, color=GREY)
    line(62, 46, "Rankings, source credits and verification files on GitHub", "Helvetica-Bold", 10, SEA)
    c.linkURL(REPO, (60, 40, 340, 57), relative=0)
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
        result.set_metadata({"title": "Selected Collatz results", "author": "Principia Collatz campaign, editorial drafts"})
        index = result[0]
        for rect, start in links:
            index.insert_link({"kind": fitz.LINK_GOTO, "from": rect, "page": start, "to": fitz.Point(0, 0)})
        result.save(OUT / "selected-collatz-results.pdf", garbage=4, deflate=True, no_new_id=True)
        print(f"Compiled {len(result)} pages.")


if __name__ == "__main__":
    main()
