#!/usr/bin/env python3
"""Exact, deterministic replication. No third-party Python modules."""
from fractions import Fraction as F
from itertools import combinations_with_replacement as multisets, product
from pathlib import Path
import os
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Assertions are required")
os.chdir(Path(__file__).resolve().parent)
lines = []


def record(name, value):
    lines.append(f"{name} = {value}")


def payments():
    # Fixed allocation gives type i object i. All binary 3-by-3 valuation arrays.
    T = range(3)
    ok = unique = 0
    for u in product(range(2), repeat=9):
        w = [[u[3*j+j]-u[3*j+i] for j in T] for i in T]
        d = [row[:] for row in w]
        for k, i, j in product(T, repeat=3):
            d[i][j] = min(d[i][j], d[i][k]+d[k][j])
        P = [(0,a,b) for a,b in product(range(-1,2), repeat=2)
             if all((0,a,b)[j]-(0,a,b)[i] <= w[i][j] for i,j in product(T, repeat=2))]
        assert bool(P) == all(d[i][i] == 0 for i in T)
        if P:
            ok += 1
            for i,j in product(T, repeat=2):
                diffs = [p[j]-p[i] for p in P]
                assert (min(diffs),max(diffs)) == (-d[j][i],d[i][j])
            unique += len(P) == 1
    record("binary menus / implementable / unique", f"512 / {ok} / {unique}")


def band(v,c,a,b):
    return (1,max(a,c),min(b,v)) if v >= a and c <= b and v >= c else (0,0,0)


def check(V,C,rule,D):
    for v,c in product(V,C):
        t,p,r = rule(v,c)
        assert v*t-p >= 0 and r-c*t >= 0 and r-p <= D
        for w in V:
            u,x,_ = rule(w,c)
            assert v*t-p >= v*u-x
        for y in C:
            u,_,z = rule(v,y)
            assert r-c*t >= z-c*u


def mechanisms(M):
    # All monotone Boolean matrices, including inefficient trades and ties.
    # In every trading column the highest IR charge is the smallest winner.
    # In each trading row the lowest IR receipt is the largest winning cost.
    T = range(M+1)
    for cuts in multisets(range(M+2),M+1):
        top = [sum(x <= v for x in cuts)-1 for v in T]
        def rule(v,c):
            return (1,cuts[c],top[v]) if cuts[c] <= v else (0,0,0)
        D = max([0]+[top[v]-cuts[c] for v,c in product(T,T) if cuts[c] <= v])
        check(T,T,rule,D)
        loss = max(max(v-c,0)-(v-c)*rule(v,c)[0] for v,c in product(T,T))
        yield D, loss, tuple(rule(v,c)[0] for v,c in product(T,T) if c < v)


def trades():
    count = tests = 0
    for M in range(7):
        rules = list(mechanisms(M))
        count += len(rules)
        T = range(M+1)
        for k in range(2*M+2):
            D = F(k,2)
            L = min(l for d,l,_ in rules if d <= D)
            assert L == max(0,(M-k//2-1)//2)
            check(T,T,lambda v,c:band(v,c,L+1,M-L-1),D)
            tests += 1
    for V,C in [((F(-2),F(1,3),F(7,2)), (F(-1),F(1,2),F(3))),
                ((1,5,9,11),(-2,1,3,8,11))]:
        for D,a in product([F(0),F(1,2),F(4)],V):
            check(V,C,lambda v,c:band(v,c,a,a+D),D)
    record("monotone matrices / cap tests", f"{count} / {tests}")


def lotteries():
    M = 3
    E = [(v,c) for v,c in product(range(M+1),repeat=2) if c < v]
    R = list(mechanisms(M))
    tests = feasible = 0
    for D in (0,F(1,2),1,2):
        masks = sorted({m for d,_,m in R if d <= D})
        for N in (1,2,3):
            # Downward closure of service counts from all admissible lotteries.
            possible = set()
            for draws in multisets(masks,N):
                possible.update(product(*(range(sum(col)+1) for col in zip(*draws))))
            for q in product(range(N+1),repeat=len(E)):
                H = []
                for (v,c),weight in zip(E,q):
                    H.append(weight+max([0]+[h for h,(x,_) in zip(H,E) if x < c-D]))
                assert (q in possible) == (max(H) <= N)
                if q in possible:
                    feasible += 1
                    prices = [min([v for (v,_),h in zip(E,H) if h > i],default=0)
                              for i in range(N)]
                    assert all(sum(band(v,c,p,p+D)[0] for p in prices) >= w
                               for (v,c),w in zip(E,q))
                tests += 1
    record("quota instances / feasible", f"{tests} / {feasible}")


def risk(M,d):
    K = M-d-1
    if K < 1:
        return F(0)
    loss = max(F((v-c)*sum(not band(v,c,p,p+d)[0] for p in range(1,K+1)),K)
               for v in range(M+1) for c in range(v+1))
    assert loss == F(K*K//4,K)
    return loss


def groves():
    tests = 0
    for M in range(1,13):
        T = range(M+1)
        for D,S,e in product((0,F(M,4),F(M,2),M),repeat=3):
            h = lambda c: F(M-D-c,2)
            k = lambda v: F(v-D,2)
            G = {(v,c): max(v-c,0)-h(c)-k(v) for v,c in product(T,T)}
            assert G[M,0]+G[0,M]-G[M,M]-G[0,0] == M
            ok = all(-S <= g <= D and min(g+h(c),g+k(v)) >= -e for (v,c),g in G.items())
            assert ok == (M <= 2*(D+S) and M <= D+2*e)
            tests += 1
    record("Groves boxes",tests)


def auction(bids,r):
    # Return winner and scaled net payments, using original bidder order for ties.
    def revenue(b):
        lo,hi = sorted(b)[-2:]
        return max(r,lo) if hi >= r else 0
    win = bids.index(max(bids)) if max(bids) >= r else None
    p = tuple(3*revenue(bids)*(i==win)-revenue(bids[:i]+bids[i+1:]) for i in range(3))
    return win,p


def reserve():
    profiles = deviations = 0
    for M in range(21):
        T = range(M+1)
        bounds = []
        for r in T:
            worst = 0
            for b in multisets(T,3):
                win,p = auction(b,r)
                assert sum(p) >= 0
                loss = 3*max(b)-3*(b[win] if win is not None else 0)+sum(p)
                worst = max(worst,loss)
                profiles += 1
            assert worst == max(3*r-3,r,2*(M-r))
            bounds.append(worst)
        assert bounds[(2*M+4)//5] == min(bounds)
    for r in range(6):
        for b in product(range(6),repeat=3):
            win,p = auction(b,r)
            for i,v in enumerate(b):
                u = 3*v*(win == i)-p[i]
                assert u >= 0
                for x in range(6):
                    w,z = auction(b[:i]+(x,)+b[i+1:],r)
                    assert u >= 3*v*(w == i)-z[i]
                    deviations += 1
    record("sorted reserve profiles / ordered deviation tests",f"{profiles} / {deviations}")


def picture(name,body,width,height):
    out = [r"\begingroup\setlength{\unitlength}{1pt}\footnotesize",
           rf"\begin{{picture}}({width},{height})"]
    out.extend(rf"\put({x},{y}){{{s}}}" for x,y,s in body)
    Path(name+".tex").write_text("\n".join(out+[r"\end{picture}\endgroup",""]))


def graphics():
    # Integer point coordinates. Numerical verification uses exact rationals throughout.
    body = []
    for j,(v,c,q) in enumerate([(3,1,2),(5,4,1),(7,6,2),(8,7,1)]):
        y = 96-22*j
        body.append((0,y-3,rf"$(v,c)=({v},{c})\quad q={q}$"))
        body.append((112+30*(c-1),y,rf"\color{{teal}}\linethickness{{1.6pt}}\line(1,0){{{30*(v-c+1)}}}"))
        for end in (c-1,v):
            body.append((112+30*end,y,r"\color{teal}\makebox(0,0){\rule{4pt}{4pt}}"))
    for x in range(9):
        body.append((112+30*x,10,rf"\makebox(0,0){{{x}}}"))
    for x in [3,7]:
        body.append((112+30*x,18,r"\color{rust}\linethickness{.6pt}\line(0,1){85}"))
        body.append((112+30*x,111,r"\color{rust}\makebox(0,0){two draws}"))
    picture("intervals",body,368,120)
    rows = []
    for M in range(1,25):
        for d in range(M):
            L = risk(M,d)
            if M == 13 and d in (0,1,2,3,4,5,8,11):
                rows.append(f"{d} & {12-d} & {(12-d)//2} & ${L}$ "+r"\\")
    Path("risks.tex").write_text("\n".join(rows)+"\n")
    record("uniform lottery tests",300)
    body = []
    for level in range(6,34,6):
        body.append((-5,18+4*level,rf"\makebox(0,0){{{level}}}"))
        body.append((4,18+4*level,r"\color[gray]{0.85}\linethickness{.25pt}\line(1,0){352}"))
    for r in range(13):
        x = 18+27*r
        body.append((x,6,rf"\makebox(0,0){{{r}}}"))
        for j,w in enumerate([max(0,3*r-3),r,2*(12-r)]):
            color = ["navy","gold","teal"][j]
            body.append((x+6*j-8,18,rf"\color{{{color}}}\rule{{5pt}}{{{4*w}pt}}"))
        if r == 5:
            body.append((x,102,r"\color{rust}\makebox(0,0){optimum}"))
    body.append((4,17,r"\line(1,0){352}"))
    picture("reserves",body,360,154)


def pdf():
    env = dict(os.environ,SOURCE_DATE_EPOCH="1704067200",TZ="UTC",LC_ALL="C")
    subprocess.run(["tectonic","-C","-Z","deterministic-mode","main.tex"],env=env,check=True)
    subprocess.run(["qpdf","--deterministic-id","--replace-input","main.pdf"],check=True)
    data = subprocess.check_output(["pdftotext","main.pdf","-"])
    assert 10 <= data.count(b"\x0c") <= 16
    for payload in (data,Path("main.pdf").read_bytes(),subprocess.check_output(["pdfinfo","main.pdf"])):
        assert not any(x in payload.lower() for x in (b"/home/",b"/mnt/",b"file://",b"/users/"))


if __name__ == "__main__":
    if sys.argv[1:] not in ([],["--pdf"]):
        raise SystemExit("Usage: python3 verify.py [--pdf]")
    payments()
    trades()
    lotteries()
    groves()
    reserve()
    graphics()
    lines.append("PASS")
    receipt = "\n".join(lines)+"\n"
    print(receipt,end="",flush=True)
    Path("verification.txt").write_text(receipt)
    if sys.argv[1:]:
        pdf()
