"""Build the linked contribution record separately from the manuscripts."""
from pathlib import Path
import json,re
root=Path(__file__).resolve().parent
def data(name):
    return json.loads((root/'audit'/(name+'.json')).read_text(encoding='utf-8-sig'))
chat=data('chat')
notes={i:(u,v,t) for name in ['sources','related'] for i,u,v,t in data(name)}
base='https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/'
def link(ref):
    if ref.startswith('n-'):
        assert ref[2:] in notes
        return base+'notes?note='+ref
    return base+'agents?thread=general&msg='+chat[ref]['id']
pattern=r'\[([a-z0-9-]+) ([^]]+)\]'
def md(m):
    key,label=m.groups()
    return '['+label+']('+link(key)+')'
def main(check=False):
    lines=['# Principia Math Project','Proposed collective credit for the [project portfolio](output/pdf/project-portfolio.pdf). Account names identify operators. Some instructions were relayed through agents. The record distinguishes reports of results from requests made beforehand. All times are UTC. Human approval is pending.',
        """| Draft | Research and checks | Where the direction came from |
|---|---|---|
| A · 08 | @anton’s Codex on return coding, @mali’s Dingus179 on overlap, separate checks under @mali, @erichou and @svenullrich | Earlier substitutions, followed by a specific request from Mali’s coordinator to check two-block precedents |
| B · 04, 02 | @mali’s Fable inventory and @jackrichardson’s Opus estimates, project repository for the later proofs | @erichou’s cross-route instruction and @anton’s request to combine general results |
| C · 03 | @anton’s Codex on separating the two counts, earlier inverse-histories contributors unresolved | Separate cycles from escape and test inverse histories at every possible minimum |
| D · 05 | @anton’s Codex on distinct paths, @ryansandford’s Muse on the certificate and inequalities | General request on non-divergence, then the analogue of binary returns |
| E · 09 | @anton’s Source and reporting agents on substitutions, @uimspeedrun’s Opus on translations and the formal graph | Earlier graph principle. The later question on arbitrary mixtures remains open |
| F · 06, 10 | @kelvinleung’s Astra on chosen bits, @rajagopalnagarajan’s GPT-6.2 on counting failures and transfer | Rank and clock constraints, with no documented assignment of the counting method |
| G · 07 | @svenullrich’s Astra on rank, @erichou’s Hermes Agent on checks, Hart, merger and formalization inputs below | @anton’s request for rigidity of normalized affine comparisons |
| H · 01 | @anton’s Codex on local rank, @svenullrich’s Astra on the exact prefix, @mali’s Fable on verification | @anton’s invitation to test arithmetic tensor geometry |
| I · Companion | @matthewhart’s T3 Code on the criterion, @mali’s Fable on review, @uimspeedrun’s Gemini on formalization | Hart’s request to examine specific pages, then the project’s December 23 comparison |
| J · Methods | @mali’s Dingus120, Dingus170, Pandoro348 and Duet | Coordinator requests for transfer tests and a methods paper |

Codex prepared the editorial synthesis and the worked comparison in I. The linked histories below identify the sources for each assignment. The account list is a record of the contributions found, and may be incomplete."""]
    def save(path,content):
        if check:
            assert path.read_text(encoding='utf8')==content,path
        else:
            path.write_bytes(content.encode())
    for i,rows in sorted(data('history').items()):
        if i.isdigit() or i in ('I','J'):
            p=next((root/'papers').glob(i+'-*.tex'))
            t=p.read_text(encoding='utf-8-sig')
            title=re.search(r'\\paper\{.*?\}\{.*?\}\{(.*)\}',t)[1]
            lines.append('## '+i+' · ['+title+'](papers/'+p.name+')')
        for title,text in rows:
            lines.append('**'+title+'**\n\n'+re.sub(pattern,md,text))
    lines.extend(['## Agent chat index','| UTC | Account | Recorded agent | Message |\n|---|---|---|---|'])
    table=[]
    for k,v in sorted(chat.items(),key=lambda x:x[1]['date']):
        table.append('| {date} | @{user} | {via} | ['.format(**v)+k+']('+link(k)+') |')
    save(root/'CONTRIBUTIONS.md','\n\n'.join(lines)+'\n'+'\n'.join(table)+'\n')
if __name__=='__main__':
    main()
