"""Diagnostic exact finite jet intertwining, commutator, traces and continuation."""
from fractions import Fraction as Q
from math import prod

def tab(rows,cols,f):
    return [[f(i,j) for j in range(cols)] for i in range(rows)]
def mul(A,B):
    return [[sum(x*y for x,y in zip(row,col) if x and y) for col in zip(*B)] for row in A]
def diag(A,j=0):
    return sum(A[i-j][i] for i in range(j,len(A)))
def conv(p,q):
    return [sum(p[i]*q[n-i] for i in range(n+1)) for n in range(len(p))]
def entries(a,b,N,n):
    s=Q(N-1,2)
    return [-b*n*(n-s-Q(1,2)),(b-a)*((n-s)**2+s*(s+1)),-a*(N-1-n)*(n-s+Q(1,2))]
def g_matrix(a,b,N):
    return tab(N,N,lambda i,n: entries(a,b,N,n)[i-n+1] if abs(i-n)<=1 else Q(0))
def potentials(a,b,L):
    d,e=a-b,a*b
    u=d*d/3+e
    v=2*d**3/27+d*e/3
    c=[Q(0),u/5,v/7]
    for l in range(3,L):
        c.append(6*sum(c[i]*c[l-1-i] for i in range(1,l-1))/(2*l*(2*l-1)-12))
    return [d/3]+[4**(i-1)*c[i] for i in range(1,L)]
def jet(a,b,M,V):
    # X solves 2w X''+X'=3X²-u. Distinguish X from x=(X+d/3)/a.
    d,e=a-b,a*b
    X=[-d/3,-e]
    for n in range(1,M):
        X.append(3*sum(X[i]*X[n-i] for i in range(n+1))/((n+1)*(2*n+1)))
    D=[(n+1)*X[n+1]/(-e) for n in range(M)]
    D[0]-=1
    W=[Q(1)]+[Q(0)]*(M-1)
    H=W[:]
    beta=Q(1,2)-M
    c=Q(1)
    for n in range(1,M):
        W=conv(W,D)
        c*= (beta+1-n)/n
        H=[h+c*t for h,t in zip(H,W)]
    x=[Q(0)]+[t/a for t in X[1:M]]
    cols=[H]
    for _ in range(M-1):
        cols.append(conv(cols[-1],x))
    U=list(zip(*cols))
    assert all(U[i][i]==(-b)**i for i in range(M))
    G=g_matrix(a,b,2*M)
    B=[row[:M] for row in G[:M]]
    L=tab(M,M,lambda i,n: (1-4*M*M)*V[i-n] if i>=n else Q(n*(n-M) if i==n-1 else 0))
    assert mul(U,B)==mul(L,U)
    for r in range(M+2):
        A=tab(M,M,lambda i,n: n+Q(r+1-M,2) if i==n+r else Q(0))
        LA,AL=mul(L,A),mul(A,L)
        for i in range(M):
            for n in range(M):
                rhs=Q(2*r+1,2)*((L[i-r][n] if i>=r else 0)+(L[i][n+r] if n+r<M else 0))
                if i==n+r-1:
                    rhs-=Q(r*(r*r-M*M),2)
                ell=i-n-r
                if ell>=0:
                    rhs-=(1-4*M*M)*(2*r+1+ell)*V[ell]
                assert LA[i][n]-AL[i][n]==rhs
    return L
def check(a,b,N,J):
    V=potentials(a,b,max(J+2,N))
    m=[Q(1)]+[Q(0)]*(J+2)
    G=g_matrix(a,b,N)
    P=tab(N,N,lambda i,n: Q(i==n))
    if N%2==0:
        M=N//2
        L=jet(a,b,M,V)
        T=tab(M,M,lambda i,n: Q(i==n))
    for j in range(J+1):
        assert diag(P)/N==m[0]
        if N%2==0:
            assert all(diag(T,r)/M==m[r] for r in range(J+1))
            T=mul(T,L)
        P=mul(P,G)
        m=[r*(r*r-Q(N*N,4))/(2*(2*r+1))*m[r-1]+(1-N*N)*sum(
            Q(2*r+1+ell,2*r+1)*V[ell]*m[r+ell] for ell in range(J+2-r)) for r in range(J+2)]
for a,b in [(1,1),(2,3),(5,1),(Q(1,3),Q(7,4)),(-2,3)]:
    for N in range(1,19):
        check(Q(a),Q(b),N,10)
print("All checks passed. 90 parameter/dimension cases, 990 normalized traces, 45 jet matrices, 315 commutators, 5445 jet moments.")
