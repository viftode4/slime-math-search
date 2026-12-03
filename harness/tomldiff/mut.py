import sys,os,random,glob
src,out,n,seed=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
random.seed(seed)
files=[open(p,'rb').read() for p in glob.glob(src+'/**/*.toml',recursive=True)]
toks=[b'"',b"'",b'"""',b"'''",b'[',b']',b'[[',b']]',b'{',b'}',b'=',b'.',b',',b'\n',b'\r\n',b'\r',b'#',b'\\',b'\\u',b'\\U',b'\\x',b'+',b'-',b'_',b'0x',b'0o',b'0b',b'inf',b'nan',b'e',b'E',b'T',b'Z',b':',b' ',b'\t',b'\x00',b'\x7f',b'\xc2\x85',b'\xe2\x80\xa8',b'\xef\xbb\xbf',b'\xff',b'1979-05-27',b'07:32:00',b'true',b'false',b'0',b'00',b'1_0',b'1__0',b'.5',b'5.',b'1e',b'"a"',b'a.b',b'\\"',b"\\'",b'\\\n',b'-0',b'+0',b'0.0',b'1e+',b'\xed\xa0\x80']
os.makedirs(out,exist_ok=True)
for i in range(n):
    b=bytearray(random.choice(files))
    for _ in range(random.choice([1,1,1,2,3])):
        k=random.randrange(5); pos=random.randrange(len(b)+1)
        if k==0: b[pos:pos]=random.choice(toks)
        elif k==1 and b: del b[pos%len(b):pos%len(b)+random.randrange(1,4)]
        elif k==2 and b: b[pos%len(b)]=random.randrange(256)
        elif k==3 and b:
            o=random.choice(files); a=random.randrange(len(o)); b[pos:pos]=o[a:a+random.randrange(1,20)]
        else:
            if b: b[pos%len(b):pos%len(b)+1]=random.choice(toks)
    open(f'{out}/m{seed}_{i}.toml','wb').write(bytes(b))
