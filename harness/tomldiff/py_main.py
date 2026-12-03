import sys,tomllib
try:
    import tomli
except Exception: tomli=None
for p in open(sys.argv[1]).read().split("\n"):
    if not p: continue
    b=open(p,'rb').read()
    try:
        s=b.decode('utf-8'); tomllib.loads(s); r='Y'
    except Exception: r='N'
    print(p,r)
