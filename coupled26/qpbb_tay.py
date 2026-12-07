"""Centred (Taylor) form of the coupled corner-cluster bound, referee26c 7 Dec.
usage: qpbb_tay.py MODE TARGET [LAMITERS]
For fixed dominance weights lam, x^T M(theta) x = sum_e kappa_e g_e(theta) mono_e(x), mono_e >= 0 for x >= 0, each g_e a
function of one or two linear forms u = alpha.theta + beta (t = tan(u/2), o = (1-cos u) t, ct = (1-cos u1) t(u2)).
Over a box centred at c with half-widths hw:  g_e(theta) >= g_e(c) + grad g_e(c).(theta-c) - rho_e  (Taylor, 2nd-order
remainder bounded with |u| <= |u_c| + du).  Hence for x >= 0
   x^T M(theta) x >= x^T M(c) x + sum_k (theta-c)_k x^T A_k x - x^T D x,
and the max over theta in the box and x (relaxed to all x) of 2 w.x - x^T M x + z(theta) is
   max_{sign s} [ w^T M_s^{-1} w + z(c) + sum_k s_k hw_k dz_k ],   M_s = M(c) - D + sum_k s_k hw_k A_k  (all PD, else inf).
Error is second order in the box width near a stationary point, where the interval form is first order."""
import sys, math, time, itertools
import numpy as np
import qpbb_np as Q
PI=math.pi
NAMES=['p0','p1','p2','b2','l2','bo','lo','p3','B0','L0','X0','X1','Br','Lr','Xr']
def forms(mx):
    rows={}
    for k,nm in enumerate(NAMES[:7]):
        a=[0.0]*7; a[k]=1.0; rows[nm]=(a,0.0)
    rows['p3']=([-1,-1,-1,0,0,0,0],1.5*PI)
    rows['B0']=([-1,0,0,0,0,0,0],PI)
    rows['L0']=([1,1,1,0,0,0,0],-0.5*PI)
    rows['X0']=([0,-1,0,-1,0,0,0],PI)
    rows['X1']=([0,0,-1,0,-1,0,0],PI)
    rows['Br']=([.5,0,0,-.5,0,-.5,0],.5*PI)
    rows['Lr']=([-.5,-.5,-.5,0,-.5,0,-.5],1.25*PI)
    q=1.0/(mx-2); rows['Xr']=([0,q,q,q,q,0,0],0.0)
    Al=np.array([rows[n][0] for n in NAMES],float); be=np.array([rows[n][1] for n in NAMES])
    return Al,be
AL,BE=forms(Q.mx)
IX={n:i for i,n in enumerate(NAMES)}
W=Q.W; mx=Q.mx; SL=Q.s
FTERMS=[(0,'p0',1),(0,'p1',1),(0,'p2',1),(0,'p3',1),(1,'B0',1),(1,'b2',1),(1,'bo',1),(1,'Br',2),
        (2,'L0',1),(2,'l2',1),(2,'lo',1),(2,'Lr',2),(3,'X0',1),(3,'X1',1),(3,'Xr',mx-2)]
VERTS=[[(0,'p0'),(1,'B0')],[(0,'p3'),(2,'L0')],[(0,'p1'),(1,'b2'),(3,'X0')],[(0,'p2'),(2,'l2'),(3,'X1')]]
import os
LAMT=int(os.environ.get('LAMT','10'))
SIGNS=np.array(list(itertools.product((-1.0,1.0),repeat=7)))
def taylor_upper(C,HW,lam,parts_only=False):
    """C,HW: n x 7 centres and half widths; lam: list per vertex of n x len(v). Returns UB (inf where unusable)."""
    n=C.shape[0]
    U=C@AL.T+BE; DU=HW@np.abs(AL).T; Am=np.abs(U)+DU
    okt=(Am<PI-1e-6).all(1)
    Ac=np.minimum(Am,PI-1e-6)
    t=np.tan(U/2); t1=(1+t*t)/2
    c=1-np.cos(U); c1=np.sin(U)
    tA=np.tan(Ac/2); t1A=(1+tA*tA)/2; t2A=tA*t1A
    c1A=np.minimum(1.0,Ac); cA=np.minimum(2.0,Ac*Ac/2)
    M=np.zeros((n,4,4)); A=np.zeros((n,7,4,4)); D=np.zeros((n,4,4))
    M[:,0,0]+=W[0]*1.0
    for (i,nm,mult) in FTERMS:
        u=IX[nm]; k=W[i]*mult
        M[:,i,i]+=k*t[:,u]
        A[:,:,i,i]+=k*t1[:,u][:,None]*AL[u][None,:]
        D[:,i,i]+=k*0.5*t2A[:,u]*DU[:,u]**2
    for vi,v in enumerate(VERTS):
        L=lam[vi]
        for a,(i,ni) in enumerate(v):
            u=IX[ni]
            # own: -(1-lam_i) W_i/2 * o(u),  o = c t
            kap=-(1-L[:,a])*W[i]/2
            o=c[:,u]*t[:,u]; o1=c1[:,u]*t[:,u]+c[:,u]*t1[:,u]
            rho=0.5*(tA[:,u]+2*c1A[:,u]*t1A[:,u]+cA[:,u]*t2A[:,u])*DU[:,u]**2
            M[:,i,i]+=kap*o; A[:,:,i,i]+=(kap*o1)[:,None]*AL[u][None,:]; D[:,i,i]+=np.abs(kap)*rho
            for b,(j,nj) in enumerate(v):
                if j==i: continue
                w_=IX[nj]
                # cross: lam_j W_i/4 * c(u_i) t(u_j) at (i,j) and (j,i)
                kap=L[:,b]*W[i]/4
                g=c[:,u]*t[:,w_]
                gr=(c1[:,u]*t[:,w_])[:,None]*AL[u][None,:]+(c[:,u]*t1[:,w_])[:,None]*AL[w_][None,:]
                rho=0.5*(1.0*tA[:,w_]*DU[:,u]**2+2*c1A[:,u]*t1A[:,w_]*DU[:,u]*DU[:,w_]+cA[:,u]*t2A[:,w_]*DU[:,w_]**2)
                for (p,q) in ((i,j),(j,i)):
                    M[:,p,q]+=kap*g; A[:,:,p,q]+=kap[:,None]*gr; D[:,p,q]+=np.abs(kap)*rho
    if parts_only: return M-D,A,okt
    zc=SL*(1+(C[:,5]+C[:,6])/(2*PI)); zg=np.zeros(7); zg[5]=zg[6]=SL/(2*PI)
    base=M-D
    out=np.full(n,-np.inf)
    for S in np.array_split(SIGNS,8):
        Ms=base[:,None]+np.einsum('sk,nk,nkab->nsab',S,HW,A)
        ev=np.linalg.eigvalsh(Ms)
        pd=ev[...,0]>1e-12
        Mz=np.where(pd[...,None,None],Ms,np.eye(4))
        x=np.linalg.solve(Mz,np.broadcast_to(W,Mz.shape[:2]+(4,))[...,None])[...,0]
        val=np.where(pd,(x*W).sum(-1),np.inf)+zc[:,None]+(S[None]*HW*zg[None,None]).sum(-1) if False else \
            np.where(pd,(x*W).sum(-1),np.inf)+zc[:,None]+np.einsum('sk,nk,k->ns',S,HW,zg)
        out=np.maximum(out,val.max(1))
    return np.where(okt,out,np.inf)

ZG=np.zeros(7); ZG[5]=ZG[6]=SL/(2*PI)
def gval(base,A,HW,zt,want_x=False):
    """values per sign (n,128) and solutions."""
    Ms=base[:,None]+np.einsum('sk,nk,nkab->nsab',SIGNS,HW,A)
    ev=np.linalg.eigvalsh(Ms); pd=ev[...,0]>1e-12
    Mz=np.where(pd[...,None,None],Ms,np.eye(4))
    x=np.linalg.solve(Mz,np.broadcast_to(W,Mz.shape[:2]+(4,))[...,None])[...,0]
    val=np.where(pd,(x*W).sum(-1),np.inf)+zt
    return val,x
def taylor_lamopt(C,HW,lam0,iters=12):
    n=C.shape[0]
    zt=(SL*(1+(C[:,5]+C[:,6])/(2*PI)))[:,None]+np.einsum('sk,nk,k->ns',SIGNS,HW,ZG)
    zero=[np.zeros_like(l) for l in lam0]
    b0,A0,okt=taylor_upper(C,HW,zero,parts_only=True)
    NB=[];NA=[]
    for vi,l in enumerate(lam0):
        nb=[];na=[]
        for a in range(l.shape[1]):
            e=[np.zeros_like(x) for x in lam0]; e[vi][:,a]=1.0
            b1,A1,_=taylor_upper(C,HW,e,parts_only=True); nb.append(b1-b0); na.append(A1-A0)
        NB.append(nb); NA.append(na)
    def build(lam):
        b=b0.copy(); A=A0.copy()
        for vi in range(len(lam)):
            for a in range(lam[vi].shape[1]):
                l=lam[vi][:,a]; b=b+l[:,None,None]*NB[vi][a]; A=A+l[:,None,None,None]*NA[vi][a]
        return b,A
    lam=[l.copy() for l in lam0]
    b,A=build(lam); val,x=gval(b,A,HW,zt); f=val.max(1)
    for it in range(iters):
        si=val.argmax(1); xs=x[np.arange(n),si]; S=SIGNS[si]
        tgt=[]
        for vi in range(len(lam)):
            g=[]
            for a in range(lam[vi].shape[1]):
                N=NB[vi][a]+np.einsum('nk,nk,nkab->nab',S,HW,NA[vi][a])
                g.append(-np.einsum('na,nab,nb->n',xs,N,xs))
            g=np.stack(g,1); tgt.append(np.eye(lam[vi].shape[1])[g.argmin(1)])
        done=np.zeros(n,bool); nl=[l.copy() for l in lam]; nf=f.copy(); nval=val.copy(); nx=x.copy()
        for gam in (.5,.25,.125,.0625,.03125,.015625):
            cl=[(1-gam)*l+gam*t for l,t in zip(lam,tgt)]
            b,A=build(cl); v2,x2=gval(b,A,HW,zt); f2=v2.max(1)
            take=(~done)&(f2<nf-1e-12)
            nf=np.where(take,f2,nf); nval=np.where(take[:,None],v2,nval); nx=np.where(take[:,None,None],x2,nx)
            for vi in range(len(lam)): nl[vi]=np.where(take[:,None],cl[vi],nl[vi])
            done|=take
        if not done.any(): break
        lam,f,val,x=nl,nf,nval,nx
    return np.where(okt,f,np.inf)
_ENTRY=Q.upper
def combined(B):
    ub=_ENTRY(B)
    need=np.nonzero(~np.isnan(ub)&(ub>Q.GOAL))[0]
    if len(need):
        Bn=B[need]; C=Bn.mean(2); HW=(Bn[:,:,1]-Bn[:,:,0])/2
        _,lam=_ENTRY(np.stack([C,C],2),force=True,want_lam=True)
        tu=taylor_upper(C,HW,lam)
        ub[need]=np.minimum(ub[need],tu)
        need2=np.nonzero(ub[need]>Q.GOAL)[0]
        if len(need2) and LAMT:
            sub=[l[need2] for l in lam]
            tu2=taylor_lamopt(C[need2],HW[need2],sub,LAMT)
            ub[need[need2]]=np.minimum(ub[need[need2]],tu2)
    return ub

if __name__=='__main__':
    Q.run.__globals__['upper']=combined
    Q.run()
