"""V-003 independent RQ3 count: nonblank, noncomment proof-body lines per declaration.

Body = lines after the line that ends the signature with `:= by`, `:=` or `where`
(the opener line itself counts only if proof text follows it on the same line).
Theorems are always counted; `def`s only when the report lists them as proof-bearing.
"""
import re, sys
TOP = re.compile(r'^(?:(private |protected )?(theorem|lemma|def|abbrev|structure|instance|namespace|end|variable|open|import|section|attribute)\b|/--|@\[|#)')
def decls(path):
    lines = open(path, encoding='utf-8').read().splitlines()
    cur = None
    for ln in lines + ['end __EOF__']:
        if TOP.match(ln):
            if cur: yield cur
            m = re.match(r'^(?:private |protected )?(theorem|lemma|def|abbrev|instance)\s+(\S+)', ln)
            cur = dict(kind=m.group(1), name=m.group(2), lines=[ln]) if m else None
        elif cur is not None:
            cur['lines'].append(ln)
def body_count(d):
    ls = d['lines']
    for i, ln in enumerate(ls):
        code = re.sub(r'--.*', '', ln).rstrip()
        m = re.search(r'(:=\s*by|:=|\bwhere)\s*(.*)$', code)
        if m:
            rest = [m.group(2)] if m.group(2).strip() else []
            body = rest + [re.sub(r'--.*', '', l) for l in ls[i+1:]]
            return sum(1 for l in body if l.strip())
    return 0
want_defs = set(sys.argv[2].split(',')) if len(sys.argv) > 2 and sys.argv[2] else set()
tot = 0
for path in sys.argv[1].split(','):
    for d in decls(path):
        if d['kind'] in ('theorem', 'lemma') or d['name'] in want_defs:
            n = body_count(d); tot += n
            print(f"{path.split('/')[-1]:22} {d['name']:40} {n}")
print('TOTAL', tot)
