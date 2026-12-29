"""Small exact reference implementation. Dates and agents are zero based.
A head is a tuple of (left,right) pairs; a plan is a tuple of heads.
Run with python3 -B check.py. No packages or external files are needed.
"""
from fractions import Fraction as F
from functools import lru_cache
from random import Random
from collections import Counter


def cached(f):
    return lru_cache(None)(f)


def run(T, cut, arrival, d, u, stats=None, trace=False, mode="check"):
    """Use mode='one' or 'worst' to bypass exhaustive regression checks.
    Agents range from 0 to len(d)-1; those below cut propose. Use exact
    rationals, 0 <= arrival[i] < T, and square utility table u.
    """
    if stats is None:
        stats = Counter()
    if mode not in ("one", "worst", "check"):
        raise ValueError("expected one, worst, or check")
    n = len(d)
    enters = [frozenset(i for i in range(n) if arrival[i] == t)
              for t in range(T+1)]
    start = enters[0]

    def edges(S):
        return [(i,j) for i in sorted(S) for j in sorted(S) if i < cut <= j]

    def mates(a):
        return dict(a + tuple((j,i) for i,j in a))

    def child(t,S,a):
        return t+1, S.difference(mates(a)) | enters[t+1]

    @cached
    def pay(p,i):
        for k,a in enumerate(p):
            if i in mates(a):
                return d[i]**k * u[i][mates(a)[i]]
        return F(0)

    def block(p,i,j):
        return pay(p,i) < u[i][j] and pay(p,j) < u[j][i]

    def internal(a):
        m = mates(a)
        return all(u[i][j] >= 0 for i,j in m.items()) and not any(
            u[i][j] > u[i][m[i]] and u[j][i] > u[j][m[j]] for i,j in edges(m))

    def heads(S):
        left = [i for i in sorted(S) if i < cut]
        if not left:
            yield ()
            return
        i = left[0]
        yield from heads(S-{i})
        for j in sorted(S):
            if j >= cut:
                for a in heads(S-{i,j}):
                    yield ((i,j),)+a

    # Definition-level control. The proposed head need not be a conjecture.
    @cached
    def direct(t,S):
        if t == T:
            return [()]
        trials = [(a,)+p for a in heads(S) for p in direct(*child(t,S,a))]
        Q = [q for q in trials if internal(q[0])]
        return [p for p in trials if not any(block(p,*e) for e in edges(S))
                and all(any(i not in mates(q[0]) and pay(q,i) <= pay(p,i)
                            for q in Q) for i in S)]

    def da(S,E):
        choices = {i:sorted([j for k,j in E if k == i],key=lambda j:(-u[i][j],j))
                   for i in S if i < cut}
        free = sorted(choices)
        held = {}
        while free:
            i = free.pop()
            if not choices[i]:
                continue
            j = choices[i].pop(0)
            if j not in held or (u[j][i],-i) > (u[j][held[j]],-held[j]):
                if j in held:
                    free.append(held[j])
                held[j] = i
            else:
                free.append(i)
        return tuple(sorted((i,j) for j,i in held.items()))

    @cached
    def repair(t,S):
        if t == T:
            return ()
        H = []
        def ok(i,j):
            return u[i][j] >= 0 and any(i not in mates(q[0]) and
                                         pay(q,i) <= u[i][j] for q in H)
        E = set()
        while True:
            a = da(S,E)
            p = (a,)+repair(*child(t,S,a))
            stats['trials'] += 1
            assert internal(a)
            B = {e for e in edges(S) if block(p,*e)}
            if trace and t == 0:
                print("today",a,"continuation",p[1:],"blocks",sorted(B))
            if not B:
                stats['max_retries'] = max(stats['max_retries'],len(H))
                if mode == "check":
                    assert p in direct(t,S)
                return p
            assert B.isdisjoint(E)
            H.append(p)
            new = {(i,j) for i,j in edges(S) if ok(i,j) and ok(j,i)}
            assert E < new and B <= new
            E = new

    # Exact minima. Only the independent regression above calls direct.
    @cached
    def floors(t,S):
        ans = {}
        for a in heads(S):
            if not internal(a):
                continue
            wait = S.difference(mates(a))
            if not wait:
                continue
            sub = worst(*child(t,S,a))
            for i in wait:
                z = d[i]*pay(sub[i],i)
                ans[i] = min(z,ans.get(i,z))
        return ans

    @cached
    def worst(root,R):
        if root == T:
            return {i:() for i in R}
        r = {i:max(root,arrival[i]) for i in range(n) if i in R or arrival[i]>root}

        @cached
        def table(t,S):
            if t == T:
                return [()]
            f = floors(t,S)
            buckets = {}
            for a in heads(S):
                if any(u[i][j] < f[i] for i,j in mates(a).items()):
                    continue
                for q in table(*child(t,S,a)):
                    p = (a,)+q
                    if any(max(r[i],r[j]) == t and block(p,i,j) for i,j in edges(S)):
                        continue
                    key = tuple((i,j) for i in sorted(S) for j in r
                                if r[j] <= t and (i<cut) != (j<cut)
                                and d[i]**(t-max(r[i],r[j]))*pay(p,i) < u[i][j])
                    pools = buckets.setdefault(key,{})
                    if not S:
                        pools[None] = p
                    for i in S:
                        if i not in pools or pay(p,i)<pay(pools[i],i):
                            pools[i] = p
            return list(dict.fromkeys(p for b in buckets.values() for p in b.values()))

        L = table(root,R)
        assert L
        return {i:min(L,key=lambda p:pay(p,i)) for i in R}

    if mode == "one":
        return repair(0,start)
    if mode == "worst":
        return worst(0,start)
    repair(0,start)
    # Check all reachable residual pools, not just the repair path.
    seen = set()
    def check(t,S):
        if t == T or (t,S) in seen:
            return
        seen.add((t,S))
        plans = direct(t,S)
        assert plans
        w = worst(t,S)
        for i in S:
            assert w[i] in plans
            assert pay(w[i],i) == min(pay(p,i) for p in plans)
            stats['worst_checks'] += 1
        for a in heads(S):
            check(*child(t,S,a))
    check(0,start)
    stats['states'] += len(seen)
    stats['instances'] += 1


if __name__ == '__main__':
    rng = Random(4187)
    C = Counter()
    for t in (1,2,3,4):
        for n in (0,2,4,5,6):
            for repeat in range(8):
                r = [rng.randrange(t) if repeat else 0 for _ in range(n)]
                d = [F(rng.randrange(4),3) for _ in range(n)]
                u = [[rng.randrange(-1,5) for _ in range(n)] for _ in range(n)]
                run(t,n//2,r,d,u,C)
    U = [[0,0,0,2,1,4],[0,0,0,1,3,2],[0,0,0,5,1,2],
         [5,2,3,0,0,0],[3,5,4,0,0,0],[1,3,4,0,0,0]]
    run(2,3,[0,0,0,0,1,0],[F(x,10) for x in [9,6,6,3,6,3]],U,C,True)
    assert C['max_retries'] >= 3
    print(dict(sorted(C.items())))
