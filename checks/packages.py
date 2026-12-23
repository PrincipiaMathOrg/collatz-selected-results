"""Verify the source distribution, provenance table and inventory."""
from pathlib import Path
import hashlib, zipfile, csv, json, sys
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
from assemble import groups,combine,out
import history, fitz
history.main(check=True)
hashes=dict(line.split()[::-1] for line in (out/'SHA256SUMS').read_text().splitlines())
assert sorted(i for ids in groups.values() for i in ids)==[f'{n:02d}' for n in range(1,11)]+['I','J']
for name,ids in groups.items():
    archive=out/(name+'.zip')
    assert hashlib.sha256(archive.read_bytes()).hexdigest()==hashes[archive.name]
    with zipfile.ZipFile(archive) as z:
        assert sorted(z.namelist())==['main.tex','selection.sty']
        assert z.read('main.tex').decode()==combine(name[0],ids)
        assert z.read('selection.sty')==(root/'papers'/'selection.sty').read_text(encoding='utf8').encode()
    with fitz.open(out/(name+'.pdf')) as d:
        assert d.metadata['author']=='Principia Math Project'
        assert 'Principia Math Project' in d[0].get_text()
        assert sum('Research history and contributions' in page.get_text() for page in d)==len(ids)
        urls={a.get('uri') for page in d for a in page.get_links()}
        for i in ids:
            for heading,para in history.data('history')[i]:
                for ref,label in history.re.findall(history.pattern,para):
                    assert history.link(ref) in urls,(name,ref)
print(f'{len(groups)} source bundles and linked research histories checked.')
