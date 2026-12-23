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
 'B':('Cancellation and effective denominator bounds for rational Collatz cycles',
 r"""Two methods detect when the denominator of a rational cycle must grow. First we exploit the number of valleys and the arithmetic of repeated blocks. Then we discard the fixed bound on the number of pieces and choose the origin of the word to control one local discrepancy. The first approach explains why cancellation changes at three valleys. The second gives an effective test even near multiplier one. Both apply to restricted words. Neither gives a decomposition of every possible integral cycle."""),
 'F':('Constructing and counting simultaneous Collatz mergers',
 r"""How often can two affine inputs be made to agree at a common time? We first choose a binary extension and bound its length uniformly in the slope gap and offset. We then count prefixes that have still failed, and transport the count to powers of three. Two earlier comparisons follow for almost all parameters in each fixed progression. A prescribed successful extension alone gives no such frequency, while the frequency alone leaves individual failures possible.""")}
def read(i):
    return next((root/'papers').glob(i+'-*.tex')).read_text(encoding='utf-8-sig')
def combine(k,ids):
    if len(ids)==1:return read(ids[0])
    title,abstract=front[k]
    pre=[r'\documentclass[11pt]{article}',r'\usepackage{selection}']
    body=[r'\begin{document}',r'\paper{'+k+'}{'+('Rational cycles' if k=='B' else 'Affine mergers')+'}{'+title+'}',r'\abstracttext{'+abstract+'}']
    for j,i in enumerate(ids,1):
        a,b=read(i).split(r'\begin{document}')
        pre.append(a.split(r'\usepackage{selection}')[1])
        b=b.split(r'\end{document}')[0].strip()
        heading=re.search(r'\\paper\{.*?\}\{.*?\}\{(.*)\}',b)[1]
        b=b.split('\n',1)[1]
        if j==2:body.append(r'\clearpage')
        body.extend([r'\section*{Part '+str(j)+'. '+heading+'}',r'\setcounter{section}{0}\setcounter{theorem}{0}\setcounter{equation}{0}',
                     r'\renewcommand{\theHsection}{p'+str(j)+r'.\arabic{section}}\renewcommand{\theHtheorem}{p'+str(j)+r'.\arabic{theorem}}\renewcommand{\theHequation}{p'+str(j)+r'.\arabic{equation}}',
                     b.replace(r'\abstracttext{',r'\heading{Overview.} {')])
    return '\n'.join(pre+body+[r'\end{document}'])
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
