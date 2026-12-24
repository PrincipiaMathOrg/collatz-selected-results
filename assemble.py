"""Make individual pdfLaTeX source bundles and typeset the two combined manuscripts."""
from pathlib import Path
import re,zipfile,subprocess,shutil,hashlib
root=Path(__file__).resolve().parent
out=root/'candidates'
out.mkdir(exist_ok=True)
groups={
 'A-returns':('08',),
 'B-denominators':('04','02'),
 'C-bridges':('03',),
 'D-blocks':('05',),
 'E-companions':('09',),
 'F-mergers':('06','10'),
 'G-affine-rank':('07',),
 'H-hankel':('01',),
 'I-criterion':('I',),
 'J-controls':('J',)}
front={
 'B':('Cancellation and denominator bounds in rational Collatz cycles',
 r"""Every nonempty parity word determines a rational cycle of the shortcut Collatz map. For words of length $S$ with a fixed number $r$ of cyclic runs of ones and $3^K<2^S<4^K$, where $K$ counts the ones, we obtain a lower bound of $S/r-o(S)$ binary digits for the reduced denominator. In primitive words, cancellation removes only $o(S)$ digits for two runs but can remove more than $S/4$ digits for three runs. We also give bounds for words assembled from long pieces. A suitable rotation gives an effective estimate for arbitrarily many pieces, even when the multiplier of the whole word is close to one."""),
 'F':('Constructing and counting simultaneous Collatz mergers',
 r"""For integers $g\ge0$ and $c$, we construct a residue class modulo $2^s$ on which $x$ and $3^g x+c$ agree after $s$ shortcut Collatz steps. We bound $s$ explicitly and show that for each fixed pair $(g,c)\ne(0,0)$ the proportion of classes on which the two iterates remain distinct as affine functions is of order $s^{-1/2}$. For $B=2^{812+66t}-12$, the orbits of $B$ and $9B-1$ each meet the orbit of a smaller positive integer for a set of parameters $t$ of relative density one in every arithmetic progression.""")}

def read(i):
    return next((root/'papers').glob(i+'-*.tex')).read_text(encoding='utf-8-sig')


def combine(k, ids):
    if len(ids) == 1:
        return read(ids[0])
    title, abstract = front[k]
    running = 'Rational cycles' if k == 'B' else 'Affine mergers'
    pre = [r'\documentclass[11pt]{article}', r'\usepackage{selection}']
    body = [r'\begin{document}', rf'\paper{{{k}}}{{{running}}}{{{title}}}',
            rf'\abstracttext{{{abstract}}}']
    notes, references = [], {}
    for j, i in enumerate(ids, 1):
        header, text = read(i).split(r'\begin{document}')
        for line in header.split(r'\usepackage{selection}')[1].splitlines():
            if line and line not in pre:
                pre.append(line)
        heading = re.search(r'\\paper\{.*?\}\{.*?\}\{(.*)\}', text)[1]
        # Each part uses the joint abstract and retains its original numbering.
        text = text[text.index(r'\section{'):text.index(r'\end{document}')]
        text, sources = text.split(r'\sources')
        sources, _, bib = sources.partition(r'\begin{thebibliography}')
        notes.append(rf'\heading{{Part {j}.}} ' + sources.strip())
        for item in bib.partition(r'\end{thebibliography}')[0].split(r'\bibitem')[1:]:
            key = item.split('}', 1)[0].lstrip('{')
            if references.setdefault(key, item.strip()) != item.strip():
                raise ValueError(f'Conflicting bibliography entries for {key}')
        if j > 1:
            body.append(r'\clearpage')
        body.append(rf'\section*{{Part {j}. {heading}}}')
        for counter in ('section', 'theorem', 'equation'):
            body.append(rf'\setcounter{{{counter}}}{{0}}')
            body.append(rf'\renewcommand{{\theH{counter}}}{{p{j}.\arabic{{{counter}}}}}')
        body.append(text.strip())
    body.extend([r'\sources', '\n\n'.join(notes)])
    if references:
        body.extend([r'\begin{thebibliography}{' + str(len(references)) + '}', r'\small'])
        body.extend(r'\bibitem' + references[key] + '\n' for key in sorted(references))
        body.append(r'\end{thebibliography}')
    return '\n'.join(pre + body + [r'\end{document}', ''])


if __name__=='__main__':
    for name,ids in groups.items():
        src=combine(name[0],ids)
        folder=root/'tmp'/'source'/name
        folder.mkdir(exist_ok=True,parents=True)
        with zipfile.ZipFile(out/(name+'.zip'),'w') as z:
            for file,data in [('main.tex',src.encode()),('selection.sty',(root/'papers'/'selection.sty').read_text(encoding='utf8').encode())]:
                z.writestr(zipfile.ZipInfo(file),data,compress_type=zipfile.ZIP_DEFLATED)
        if len(ids)>1 or not ids[0].isdigit():
            with zipfile.ZipFile(out/(name+'.zip')) as z:z.extractall(folder)
            for _ in range(2):
                subprocess.run(['pdflatex','-no-shell-escape','-halt-on-error','-interaction=nonstopmode','main.tex'],cwd=folder,stdout=subprocess.DEVNULL,check=True)
            log=(folder/'main.log').read_text(errors='ignore')
            for line in log.splitlines():
                if re.search(r'Overfull|undefined|multiply defined|duplicate|destination with the same',line,re.I):raise ValueError(line)
            shutil.copyfile(folder/'main.pdf',out/(name+'.pdf'))
        else:
            shutil.copyfile(next((root/'output'/'pdf').glob(ids[0]+'-*.pdf')),out/(name+'.pdf'))
        print(name,flush=True)
    (out/'SHA256SUMS').write_text(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+f.name+'\n' for f in sorted(out.glob('*.zip'))))
