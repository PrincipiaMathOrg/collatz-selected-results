"""Verify the source distribution, provenance table and inventory."""
from pathlib import Path
import hashlib, re, zipfile, sys
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
from assemble import groups,combine,out
import history, fitz
history.main(check=True)
record = (root / 'CONTRIBUTIONS.md').read_text(encoding='utf8')
for rows in history.data('history').values():
    for _, paragraph in rows:
        for key, _ in re.findall(history.pattern, paragraph):
            assert history.link(key) in record, key

hashes=dict(line.split()[::-1] for line in (out/'SHA256SUMS').read_text().splitlines())
assert sorted(i for ids in groups.values() for i in ids)==[f'{n:02d}' for n in range(1,11)]+['I','J']
for name,ids in groups.items():
    archive=out/(name+'.zip')
    assert hashlib.sha256(archive.read_bytes()).hexdigest()==hashes[archive.name]
    with zipfile.ZipFile(archive) as z:
        assert sorted(z.namelist())==['main.tex','selection.sty']
        main = z.read('main.tex').decode()
        assert main == combine(name[0], ids)
        assert z.read('selection.sty')==(root/'papers'/'selection.sty').read_text(encoding='utf8').encode()
    assert 'Research history and contributions' not in main, name
    assert 'agents?thread=' not in main, name
    assert main.count(r'\abstracttext{') == main.count(r'\sources') == 1, name
    keys = re.findall(r'\\bibitem\{([^}]+)\}', main)
    assert len(keys) == len(set(keys)), name
    with fitz.open(out / (name + '.pdf')) as d:
        first = d[0].get_text()
        if name == 'B-denominators':
            assert 'Principia Collatz Project Collaboration' in first
            assert not d.metadata['author']
        else:
            assert d.metadata['author'] == 'Principia Math Project'
            assert 'Principia Math Project' in first
        assert 'AI systems' in first, name
        urls = {link['uri'] for page in d for link in page.get_links() if 'uri' in link}
        assert any(url.endswith('/CONTRIBUTIONS.md') for url in urls), name
        assert not any('agents?thread=' in url for url in urls), name
        for note in re.findall(r'\\noteref\{([^}]+)\}', main):
            assert history.base + 'notes?note=n-' + note in urls, (name, note)
print(f'{len(groups)} source bundles, mathematical note links and contribution record checked.')
