"""numpy-batched float B&B for the coupled pentagonal corner cluster (same model as qpbb.py, referee26c 7 Dec).
usage: qpbb_np.py MODE TARGET [LAMITERS]   MODE in hex hexhalf small.  Proves (in floats) coupled loss >= TARGET,
i.e. max over all angle boxes of the coupled upper bound <= PL - TARGET.  Splitting tree: bisect widest coordinate.
LAMITERS>0 adds Frank-Wolfe on convex dominance weights (closes the min-max gap of the 36 discrete choices)."""
import sys, math, time, itertools
import numpy as np
h=2.6744; s=0.14421432; b_=0.00853099; c_=0.02996199; d_=-0.00636818
a_=1/(6*math.tan(math.pi/6))-6*b_
plane=lambda m,w,k: a_+b_*m+c_*w+d_*k
PI=math.pi
mid=sys.argv[1] if len(sys.argv)>1 else 'hex'
wx=.5 if mid=='hexhalf' else 1.0
mx=5 if mid=='small' else 6
W=np.array([1.0,1.0,1.0,wx])
PL=plane(5,2,1)+2*plane(5,2,0)+wx*plane(mx,0,0)
TARGET=float(sys.argv[2]) if len(sys.argv)>2 else .006
LAMIT=int(sys.argv[3]) if len(sys.argv)>3 else 0
GOAL=PL-TARGET
EPS=1e-12

def lin(B,co,const):
    lo=np.full(B.shape[0],const); hi=np.full(B.shape[0],const)
    for k,c in enumerate(co):
        if c>0: lo=lo+c*B[:,k,0]; hi=hi+c*B[:,k,1]
        elif c<0: lo=lo+c*B[:,k,1]; hi=hi+c*B[:,k,0]
    return np.stack([lo,hi],1)
def var(B,k): return B[:,k,:]
def derived(B):
    d={}
    d['p3']=lin(B,(-1,-1,-1,0,0,0,0),1.5*PI)
    d['B0']=lin(B,(-1,0,0,0,0,0,0),PI)
    d['L0']=lin(B,(1,1,1,0,0,0,0),-0.5*PI)
    d['X0']=lin(B,(0,-1,0,-1,0,0,0),PI)
    d['X1']=lin(B,(0,0,-1,0,-1,0,0),PI)
    d['Br']=lin(B,(.5,0,0,-.5,0,-.5,0),.5*PI)
    d['Lr']=lin(B,(-.5,-.5,-.5,0,-.5,0,-.5),1.25*PI)
    return d
def clip(I): return np.clip(I,EPS,PI-EPS)
def T(x): return np.tan(x/2)
def wf(ivs,nfree,total,fixed=0.0):
    ivs=[clip(I) for I in ivs]
    slo=sum(I[:,0] for I in ivs); shi=sum(I[:,1] for I in ivs)
    ok=(slo<=total+1e-12)&(shi+nfree*PI>=total-1e-12)
    lo=np.zeros(len(slo)); hi=np.full(len(slo),PI)
    for _ in range(55):
        m=(lo+hi)/2
        tot=nfree*m+sum(np.clip(m,I[:,0],I[:,1]) for I in ivs)
        less=tot<total
        lo=np.where(less,m,lo); hi=np.where(less,hi,m)
    v=np.minimum(lo,PI-1e-9)
    val=fixed+nfree*T(v)+sum(T(np.clip(v,I[:,0],I[:,1])) for I in ivs)
    return np.where(ok,val*(1-1e-12),np.nan)
def upper(B,force=False,want_lam=False):
    """returns UB per box (nan = infeasible box); want_lam: also the dominance weights used."""
    n=B.shape[0]; d=derived(B)
    feas=np.ones(n,bool)
    for I in d.values(): feas&=(I[:,1]>1e-9)&(I[:,0]<PI-1e-9)
    p0,p1,p2,b2,l2,bo,lo=[var(B,k) for k in range(7)]
    F=np.stack([wf([p0,p1,p2,d['p3']],0,1.5*PI,1.0), wf([d['B0'],b2,bo],2,2*PI),
                wf([d['L0'],l2,lo],2,2*PI), wf([d['X0'],d['X1']],mx-2,2*PI)],1)
    feas&=~np.isnan(F).any(1)
    F=np.where(np.isnan(F),1.0,F)
    z=s*(1+(bo[:,1]+lo[:,1])/(2*PI))
    best=(W/F).sum(1)
    V=[[(0,p0),(1,d['B0'])],[(0,d['p3']),(2,d['L0'])],[(0,p1),(1,b2),(3,d['X0'])],[(0,p2),(2,l2),(3,d['X1'])]]
    # per vertex per (i, j): own-loss and cross-gain coefficients
    tlo=lambda I: T(clip(I)[:,0]); thi=lambda I: T(clip(I)[:,1])
    clo=lambda I: 1-np.cos(clip(I)[:,0]); chi=lambda I: 1-np.cos(clip(I)[:,1])
    base=np.zeros((n,4,4)); base[:,range(4),range(4)]=W*F
    # contribution matrices for vertex v with dominant index jidx (as discrete)
    contrib=[]   # contrib[v][jidx] = (own: n x 4 x 4 subtract-part for all i!=j, cross part)
    own=[]; cross=[]
    for v in V:
        ov=[]; cv=[]
        for jidx,(jc,jI) in enumerate(v):
            O=np.zeros((n,4,4)); C=np.zeros((n,4,4)); tj=tlo(jI)
            for (i,I) in v:
                O[:,i,i]+=W[i]*chi(I)*thi(I)/2      # own penalty for i (removed when i is dominant)
                if i==jc: continue
                a=W[i]*clo(I)*tj/4; C[:,i,jc]+=a; C[:,jc,i]+=a
            ov.append(O); cv.append(C)
        own.append(ov); cross.append(cv)
    # with weights lam_v (simplex over cells at v): M = base - sum_v [ sum_i (1-lam_i) own_i ] + sum_v sum_j lam_j cross_j
    ownD=[[np.zeros((n,4,4)) for _ in v] for v in V]
    for vi,v in enumerate(V):
        for jidx,(jc,_) in enumerate(v):
            D=np.zeros((n,4,4)); D[:,jc,jc]=own[vi][jidx][:,jc,jc]; ownD[vi][jidx]=D  # own term of cell jc at v
    def Mof(lam):  # lam: list per vertex of n x len(v)
        M=base.copy()
        for vi,v in enumerate(V):
            for jidx in range(len(v)):
                l=lam[vi][:,jidx][:,None,None]
                M=M-(1-l)*ownD[vi][jidx]+l*cross[vi][jidx]
        return M
    def qp(M):
        ev=np.linalg.eigvalsh(M)
        pd=ev[:,0]>1e-12
        Ms=np.where(pd[:,None,None],M,np.eye(4)[None])
        x=np.linalg.solve(Ms,np.broadcast_to(W,(n,4))[...,None])[...,0]
        val=np.where(pd,(x*W).sum(1),np.inf)
        return val,x
    bestch=np.full(n,-1)
    choices=list(itertools.product(*[range(len(v)) for v in V]))
    for ci,ch in enumerate(choices):
        lam=[np.tile(np.eye(len(v))[j],(n,1)) for v,j in zip(V,ch)]
        val,_=qp(Mof(lam))
        better=val<best; best=np.where(better,val,best); bestch=np.where(better,ci,bestch)
    lam=[np.zeros((n,len(v))) for v in V]
    for vi,v in enumerate(V):
        for ci,ch in enumerate(choices):
            m=bestch==ci; lam[vi][m,ch[vi]]=1.0
    if LAMIT:
        sel=np.nonzero((bestch>=0)&((best+z>GOAL)|force)&feas)[0]
        if len(sel):
            lam=[np.zeros((n,len(v))) for v in V]
            for vi,v in enumerate(V):
                for ci,ch in enumerate(choices):
                    m=bestch==ci; lam[vi][m,ch[vi]]=1.0
            f,x=qp(Mof(lam))
            for it in range(LAMIT):
                # gradient wrt lam_j at v: -x^T (dM/dlam_j) x, dM/dlam_j = ownD_j + cross_j
                tgt=[]
                for vi,v in enumerate(V):
                    g=np.stack([-np.einsum('na,nab,nb->n',x,ownD[vi][j]+cross[vi][j],x) for j in range(len(v))],1)
                    tgt.append(np.eye(len(v))[g.argmin(1)])
                done=np.zeros(n,bool); nf=f.copy(); nlam=[l.copy() for l in lam]
                for gam in (.5,.25,.125,.0625,.03125):
                    cl=[(1-gam)*l+gam*t for l,t in zip(lam,tgt)]
                    f2,x2=qp(Mof(cl))
                    take=(~done)&(f2<f)
                    nf=np.where(take,f2,nf)
                    for vi in range(len(V)): nlam[vi]=np.where(take[:,None],cl[vi],nlam[vi])
                    x=np.where(take[:,None],x2,x); done|=take
                lam,f=nlam,nf
            best=np.minimum(best,f)
    ub=np.where(feas,best+z,np.nan)
    return (ub,lam) if want_lam else ub

def run():
    import os
    t0=time.time()
    root=np.tile(np.array([[0,PI]]*7)[None],(1,1,1)).astype(float)
    NSH=int(os.environ.get('NSH','1')); SH=int(os.environ.get('SH','0')); D0=int(os.environ.get('D0','12'))
    worst_pruned=-np.inf
    if NSH>1:
        fr=root
        for dpt in range(D0):
            w=fr[:,:,1]-fr[:,:,0]; k=w.argmax(1); ar=np.arange(len(fr)); m=(fr[ar,k,0]+fr[ar,k,1])/2
            C1=fr.copy(); C2=fr.copy(); C1[ar,k,1]=m; C2[ar,k,0]=m
            C=np.concatenate([C1,C2]); u=upper(C)
            keep=~np.isnan(u)&(u>GOAL); pr=~np.isnan(u)&~keep
            if pr.any(): worst_pruned=max(worst_pruned,u[pr].max())
            fr=C[keep]
        print(f'shard {SH}/{NSH}: frontier {len(fr)} at depth {D0}, mine {len(fr[SH::NSH])}',flush=True)
        root=fr[SH::NSH]
    stack=[root] if len(root) else []; nproc=0; K=4096; nleaf=0
    last=0; lastt=time.time()
    while stack:
        B=stack.pop()
        if B.shape[0]>K: stack.append(B[K:]); B=B[:K]
        nproc+=B.shape[0]
        w=B[:,:,1]-B[:,:,0]; k=w.argmax(1); m=(B[np.arange(len(B)),k,0]+B[np.arange(len(B)),k,1])/2
        C1=B.copy(); C2=B.copy()
        C1[np.arange(len(B)),k,1]=m; C2[np.arange(len(B)),k,0]=m
        C=np.concatenate([C1,C2]); u=upper(C)
        keep=~np.isnan(u)&(u>GOAL)
        pr=~np.isnan(u)&~keep
        if pr.any(): worst_pruned=max(worst_pruned,u[pr].max())
        nleaf+=int((~keep).sum())
        if keep.any():
            minw=(C[keep][:,:,1]-C[keep][:,:,0]).max(1).min()
            if minw<1e-7:
                print('STUCK: box width',minw,'UB',u[keep].max(),'center deg',np.degrees(C[keep][u[keep].argmax()].mean(1)).round(2),flush=True)
                print('RESULT NOT proved'); return
            stack.append(C[keep])
        if time.time()-lastt>=300 or not stack:
            lastt=time.time(); op=sum(x.shape[0] for x in stack)
            wid=min((x[:,:,1]-x[:,:,0]).max(1).min() for x in stack) if stack else 0
            print(f'{nproc} boxes, {op} open, leaves {nleaf}, min open width {wid:.2e}, {time.time()-t0:.0f}s',flush=True)
    print(f'RESULT PROVED (float) {mid} coupled loss >= {TARGET}  plane {PL:.6f} goal {GOAL:.6f} worst pruned UB {worst_pruned:.6f} boxes {nproc} {time.time()-t0:.0f}s',flush=True)

if __name__=='__main__':
    run()
