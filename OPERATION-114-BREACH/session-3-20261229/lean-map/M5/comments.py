import re,sys
src=open('/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone/ErdosTernary2.lean',encoding='utf-8').read().split('\n')
# scan block comments: track state; treat "/-" and "-/" naively (no nesting handling except depth)
depth=0; start=None; blocks=[]
in_line_comment=False
for i,l in enumerate(src,1):
    j=0
    # strip line comments
    s=l
    k=s.find('--')
    if k>=0: s=s[:k]
    while True:
        a=s.find('/-',j); b=s.find('-/',j)
        if depth==0:
            if a<0: break
            depth=1; start=i; j=a+2
        else:
            if b<0: break
            depth-=1; j=b+2
            if depth==0: blocks.append((start,i))
if depth>0: blocks.append((start,len(src)))
tail=[b for b in blocks if b[1]>=10001]
print('block comments in tail:',len(tail))
for a,b in tail:
    body='\n'.join(src[a-1:b])
    decls=re.findall(r'^(?:private |protected )?(theorem|def|lemma|axiom|structure|inductive|instance|abbrev)\s+([A-Za-z0-9_.\'?!]+)',body,re.M)
    nd=len(decls)
    if (b-a)>=3 or nd:
        first=src[a-1].strip()[:90]
        print(f'L{a}-L{b} ({b-a+1} lines) decls={nd} | {first}')
        for k,n in decls[:12]: print('     ',k,n)
