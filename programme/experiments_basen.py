"""Seitentreue für allgemeine Basisfolgen (basen.md), 03.12.2026.

Frage: Ist der Seitentreue-Satz (kein gemischtes System ist distributiv)
ein Satz über das Fakultätssystem b_j = j+1 oder über gemischte Basen
überhaupt? Rahmen, Bezeichnungen und Testfamilien wie in basen.md:

  Basisfolge b_1, b_2, ... (b_j >= 2), Horizont H_n, B_n = b_1 ... b_n,
  Gewicht W_n(d) = prod_{j=n-d+1}^{n} b_j, Gestalt c_d = a_{n-d},
  Wert V_n(c) = sum_d c_d W_n(d). Element des Horiraums: (n, c) mit c
  darstellbar in H_n, d.h. c_d < b_{n-d} für d < n und c_d = 0 für d >= n.
  Gestalten werden als c_0 + c_1 X + c_2 X^2 + ... geschrieben; X^d steht
  für das Gewicht W_n(d) (im Fakultätssystem die fallende Fakultät).

Je Testfamilie:
  1. Spaltung: ändert Z (n,c) -> (n+1,c) den Wert? Ist Z überall definiert?
  2. Gestalt-⊕ total? Anteil der Paare (c, c') darstellbarer Gestalten mit
     Koeffizienten <= K, Grad <= 3, deren Summe in keinem Horizont
     n <= N_REP darstellbar ist. Exakt per Inklusion-Exklusion über die
     Darstellbarkeitsquader (je n ist die Menge der in H_n darstellbaren
     Gestalten ein Quader [0, b_n) x [0, b_{n-1}) x ...), gegengeprüft
     durch vollständige Aufzählung bei kleinem K.
  3. Gestaltprodukt abgeschlossen? W_n(d) W_n(e) = sum_k alpha_k W_n(k),
     k <= d+e, d,e <= 4: exakt mit Fractions auf n = d+e .. 2(d+e) gelöst,
     auf n <= N_ALG geprüft (alle n, an denen jedes W_n(k), k <= d+e,
     definiert ist). Bei nicht eindeutiger Lösung (W_n(k) für große n
     linear abhängig) Suche nach einer Lösung in nichtnegativen ganzen Zahlen.
  4. Endliche Zeugen für die Mischfälle, vollständige Suche über alle
     Horizonte <= N_max (je Familie, siehe Tabelle):
       (B) ⊕ gestaltgetragen, ⊗ wertgetragen,
       (A) ⊕ wertgetragen, ⊗ gestaltgetragen (nur bei eindeutigem
           Gestaltprodukt mit alpha in N).
     Die Operationen sind Funktionen: dasselbe (op, links, rechts) bekommt
     dasselbe Ergebnis (Memo), verschiedene Paare sind unabhängige
     Unbekannte. Backtracking über die Horizonte der Termknoten; die beiden
     Seiten einer Instanz müssen dasselbe Element (Horizont und Gestalt)
     ergeben, die zweite Seite ist dadurch festgelegt und wird nur geprüft.
     Konfliktgesteuerter Rücksprung (siehe suche()), gegengeprüft gegen
     schlichtes Backtracking (Selbsttest, Punkt 0). Jeder gefundene Zeuge
     wird unabhängig nachgeprüft; zu jeder unerfüllbaren Menge wird ein
     minimaler unerfüllbarer Kern ausgegeben.
  5. Übersicht.

Kontrolle: Für b_j = j+1 müssen (B)(i) und (B)(ii) unerfüllbar sein
(Lean: side_fidelity_B_three_instances, side_fidelity_B_pair).

Aufruf: python3 -I programme/experiments_basen.py
Ausgabe: stdout und daten/basen/ergebnisse.txt
"""

from __future__ import annotations

import os
import sys
import time
from fractions import Fraction
from itertools import combinations, product
from math import isqrt

HIER = os.path.dirname(os.path.abspath(__file__))
AUSGABE = os.path.normpath(os.path.join(HIER, "..", "daten", "basen", "ergebnisse.txt"))

N_ALG = 40        # Prüfbereich der Strukturkonstanten (Punkt 3)
N_REP = 1000      # Horizontschranke für Darstellbarkeit von Summen (Punkt 2)
K_ADD = 12        # Koeffizientenschranke Punkt 2
DEG_ADD = 3       # Gradschranke Punkt 2
DE_MAX = 4        # d, e <= DE_MAX in Punkt 3
BUDGET = 1_500_000  # Suchknoten je Instanzmenge in Punkt 4

ZEILEN: list[str] = []


def out(s: str = "") -> None:
    print(s, flush=True)
    ZEILEN.append(s)


def fib(k: int) -> int:
    a, b = 0, 1
    for _ in range(k):
        a, b = b, a + b
    return a


# Name, Formel, b(j) (j ab 1), N_max für die Zeugensuche. Untergrenzen:
# Fall (A)(b) braucht die Konstante 6·6 = 36 als Gestalt (Fakultät erst ab
# h = 36); in der langsamen Familie braucht (B)(i) die Konstante 9 (erst ab
# h = 64, b_64 = 10), mit N_max = 40 wäre (B) dort nur an der Schranke
# unerfüllbar. Die Suche ist schnell genug für reichliche Schranken.
FAMILIEN = [
    ("Fakultät", "j+1", lambda j: j + 1, 60),
    ("verschoben", "j+2", lambda j: j + 2, 60),
    ("gerade", "2j", lambda j: 2 * j, 60),
    ("exponentiell", "2^j", lambda j: 2 ** j, 60),
    ("quadratisch", "(j+1)^2", lambda j: (j + 1) ** 2, 60),
    ("langsam", "isqrt(j)+2", lambda j: isqrt(j) + 2, 200),
    ("Fibonacci", "F_{j+2}", lambda j: fib(j + 2), 60),
    ("schl. konstant", "2,3,3,3,...", lambda j: 2 if j == 1 else 3, 60),
    ("konstant", "10", lambda j: 10, 60),
    ("periodisch", "2,3,2,3,...", lambda j: 2 if j % 2 else 3, 60),
]


# ---------------------------------------------------------------------------
# Gestalten und Basisfolge
# ---------------------------------------------------------------------------

def norm(c) -> tuple:
    c = list(c)
    while c and c[-1] == 0:
        c.pop()
    return tuple(c)


def sadd(c1: tuple, c2: tuple) -> tuple:
    n = max(len(c1), len(c2))
    return norm((c1[i] if i < len(c1) else 0) + (c2[i] if i < len(c2) else 0)
                for i in range(n))


def fmt_c(c: tuple) -> str:
    if not c:
        return "0"
    teile = []
    for d, x in enumerate(c):
        if x == 0:
            continue
        if d == 0:
            teile.append(str(x))
        else:
            mon = "X" if d == 1 else f"X^{d}"
            teile.append(mon if x == 1 else f"{x}{mon}")
    return "+".join(teile)


def fmt_v(v: int) -> str:
    if v < 10 ** 12:
        return str(v)
    s = str(v)
    return f"{s[0]}.{s[1:3]}e{len(s) - 1}"


class Basis:
    def __init__(self, name, formel, f, nmax):
        self.name, self.formel, self.nmax = name, formel, nmax
        lim = max(N_REP, N_ALG, nmax) + 10
        self.b = [0] + [f(j) for j in range(1, lim + 1)]
        top = max(N_ALG, nmax) + 2
        self.W = []
        for n in range(top + 1):
            row = [1]
            for d in range(1, n + 1):
                row.append(row[-1] * self.b[n - d + 1])
            self.W.append(row)
        self._alpha: dict = {}

    def Bn(self, n: int) -> int:
        return self.W[n][n]

    def rep(self, c: tuple, n: int) -> bool:
        if len(c) > n:
            return False
        b = self.b
        return all(c[d] < b[n - d] for d in range(len(c)))

    def val(self, n: int, c: tuple) -> int:
        Wn = self.W[n]
        return sum(x * Wn[d] for d, x in enumerate(c))

    def enc(self, v: int, n: int):
        if v >= self.Bn(n):
            return None
        c = []
        for d in range(n):
            base = self.b[n - d]
            c.append(v % base)
            v //= base
        return norm(c)

    def minhor(self, c: tuple, lim: int):
        for n in range(lim + 1):
            if self.rep(c, n):
                return n
        return None

    # --- Strukturkonstanten (Punkt 3) ---
    def alpha(self, d: int, e: int):
        """Eindeutige alpha in N mit W(d)W(e) = sum alpha_k W(k) für alle
        n >= d+e (bis N_ALG), sonst None."""
        if d > e:
            d, e = e, d
        if d == 0:
            return tuple([0] * e + [1])
        key = (d, e)
        if key not in self._alpha:
            r = strukturkonstanten(self, d, e)
            self._alpha[key] = r["alpha"] if r["typ"] == "eindeutig_N" else None
        return self._alpha[key]

    def sprod(self, c1: tuple, c2: tuple):
        acc: dict = {}
        for d, x in enumerate(c1):
            if x == 0:
                continue
            for e, y in enumerate(c2):
                if y == 0:
                    continue
                al = self.alpha(d, e)
                if al is None:
                    return None
                for k, a in enumerate(al):
                    if a:
                        acc[k] = acc.get(k, 0) + x * y * a
        if not acc:
            return ()
        return norm(acc.get(k, 0) for k in range(max(acc) + 1))


# ---------------------------------------------------------------------------
# Punkt 1: Spaltung
# ---------------------------------------------------------------------------

def spaltung(B: Basis):
    for n in range(2, 31):
        for d in range(1, n):
            if B.W[n][d] != B.W[n + 1][d]:
                c = tuple([0] * d + [1])
                return (n, c, B.W[n][d], B.W[n + 1][d])
    return None


def z_total(B: Basis):
    for j in range(1, N_REP):
        if B.b[j + 1] < B.b[j]:
            return j
    return None


# ---------------------------------------------------------------------------
# Punkt 2: Gestalt-⊕ total?
# ---------------------------------------------------------------------------

def quader(B: Basis, cap: int, deg: int):
    S = set()
    for n in range(N_REP + 1):
        S.add(tuple(min(cap, B.b[n - d]) if d < n else 1 for d in range(deg + 1)))
    S = sorted(S)
    return [x for x in S
            if not any(y != x and all(yi >= xi for yi, xi in zip(y, x)) for y in S)]


def ie_terme(boxes):
    """Indikator der Vereinigung als signierte Summe von Quadern."""
    terme = []
    for r in range(1, len(boxes) + 1):
        for comb in combinations(boxes, r):
            box = tuple(min(z) for z in zip(*comb))
            terme.append(((-1) ** (r + 1), box))
    return terme


def f1(a: int, t: int, u: int) -> int:
    """#{(x,y): 0<=x<a, 0<=y<t, x+y<u}"""
    return sum(max(0, min(t, u - x)) for x in range(min(a, u)))


def summe_total(B: Basis, K: int, deg: int):
    ops = ie_terme(quader(B, K + 1, deg))
    sums = ie_terme(quader(B, 2 * K + 1, deg))
    nrep = 0
    for s, box in ops:
        p = s
        for x in box:
            p *= x
        nrep += p
    gut = 0
    for s1, A in ops:
        for s2, T in ops:
            for s3, U in sums:
                p = s1 * s2 * s3
                for a, t, u in zip(A, T, U):
                    p *= f1(a, t, u)
                    if p == 0:
                        break
                gut += p
    return nrep, nrep * nrep, nrep * nrep - gut


def summe_total_brute(B: Basis, K: int, deg: int):
    # Schranken je Horizont n direkt aus b (auf 2K+1 gekappt, das ändert
    # für Koeffizienten <= 2K nichts), ohne Quader-Maximierung und ohne
    # Inklusion-Exklusion.
    caps = {tuple(min(2 * K + 1, B.b[n - d]) if d < n else 1 for d in range(deg + 1))
            for n in range(N_REP + 1)}

    def rep_irgendwo(c):
        return any(all(x < y for x, y in zip(c, cap)) for cap in caps)
    shapes = [c for c in product(range(K + 1), repeat=deg + 1) if rep_irgendwo(c)]
    cache: dict = {}
    fail = 0
    for c in shapes:
        for c2 in shapes:
            s = tuple(x + y for x, y in zip(c, c2))
            if s not in cache:
                cache[s] = rep_irgendwo(s)
            fail += not cache[s]
    return len(shapes), len(shapes) ** 2, fail


def summe_zeuge(B: Basis, K: int):
    for d in range(DEG_ADD + 1):
        for lam in range(1, K + 1):
            c = tuple([0] * d + [lam])
            if B.minhor(c, N_REP) is None:
                continue
            s = tuple([0] * d + [2 * lam])
            if B.minhor(s, N_REP) is None:
                return c
    return None


# ---------------------------------------------------------------------------
# Punkt 3: Strukturkonstanten
# ---------------------------------------------------------------------------

def gauss(rows, rhs):
    m, ncol = len(rows), len(rows[0])
    A = [list(r) + [y] for r, y in zip(rows, rhs)]
    piv = []
    r = 0
    for c in range(ncol):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        inv = A[r][c]
        A[r] = [x / inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
        if r == m:
            break
    konsistent = all(A[i][ncol] == 0 for i in range(r, m))
    return konsistent, piv, A[:r]


class BudgetErschoepft(Exception):
    pass


def nichtneg_loesung(rows, rhs, budget=300_000):
    """Lösung in nichtnegativen ganzen Zahlen von rows * alpha = rhs
    (alle Einträge > 0, Spalte 0 überall 1). None = keine, 'Budget' = offen."""
    ncol = len(rows[0])
    sol = [0] * ncol
    zaehler = [0]

    def rec(k, rem):
        zaehler[0] += 1
        if zaehler[0] > budget:
            raise BudgetErschoepft
        if k == 0:
            if rem[0] >= 0 and all(x == rem[0] for x in rem):
                sol[0] = rem[0]
                return True
            return False
        hi = min(rem[i] // rows[i][k] for i in range(len(rows)))
        for a in range(hi, -1, -1):
            sol[k] = a
            if rec(k - 1, [rem[i] - a * rows[i][k] for i in range(len(rows))]):
                return True
        sol[k] = 0
        return False

    try:
        return tuple(sol) if rec(ncol - 1, list(rhs)) else None
    except BudgetErschoepft:
        return "Budget"


def strukturkonstanten(B: Basis, d: int, e: int):
    D = d + e
    def zeile(n):
        return [B.W[n][k] for k in range(D + 1)], B.W[n][d] * B.W[n][e]
    # Lösen auf n = D .. 2D
    pts = list(range(D, 2 * D + 1))
    rows = [[Fraction(x) for x in zeile(n)[0]] for n in pts]
    rhs = [Fraction(zeile(n)[1]) for n in pts]
    kons, piv, red = gauss(rows, rhs)
    alpha = None
    if kons and len(piv) == D + 1:
        alpha = [red[i][D + 1] for i in range(D + 1)]
        ok = all(sum(a * w for a, w in zip(alpha, zeile(n)[0])) == zeile(n)[1]
                 for n in range(D, N_ALG + 1))
        if not ok:
            alpha = None
    if alpha is None:
        # ganzer Prüfbereich
        pts = list(range(D, N_ALG + 1))
        rows = [[Fraction(x) for x in zeile(n)[0]] for n in pts]
        rhs = [Fraction(zeile(n)[1]) for n in pts]
        kons, piv, red = gauss(rows, rhs)
        if not kons:
            return {"typ": "unloesbar", "rang": len(piv)}
        if len(piv) == D + 1:
            alpha = [red[i][D + 1] for i in range(D + 1)]
        else:
            # nicht eindeutig: Suche in N
            dist = {}
            for n in range(D, N_ALG + 1):
                r, y = zeile(n)
                dist[tuple(r)] = y
            rws = list(dist.keys())
            s = nichtneg_loesung(rws, [dist[r] for r in rws])
            if s == "Budget":
                return {"typ": "mehrdeutig_offen", "rang": len(piv)}
            if s is None:
                return {"typ": "mehrdeutig_ohne_N", "rang": len(piv)}
            return {"typ": "mehrdeutig_N", "rang": len(piv), "alpha": s}
    if all(a.denominator == 1 and a >= 0 for a in alpha):
        al = tuple(int(a) for a in alpha)
        # gilt die Identität auch für kleinere n, an denen alles definiert ist?
        deg = max(k for k, a in enumerate(al) if a) if any(al) else 0
        lo = max(d, e, deg)
        alle = all(sum(a * B.W[n][k] for k, a in enumerate(al) if a) == B.W[n][d] * B.W[n][e]
                   for n in range(lo, D))
        return {"typ": "eindeutig_N", "alpha": al, "ab": lo if alle else D}
    return {"typ": "eindeutig_nicht_N", "alpha": tuple(alpha)}


def fmt_alpha(al) -> str:
    teile = []
    for k in range(len(al) - 1, -1, -1):
        a = al[k]
        if a == 0:
            continue
        teile.append(f"{a}·W{k}" if a != 1 else f"W{k}")
    return " + ".join(teile) if teile else "0"


# ---------------------------------------------------------------------------
# Punkt 4: Terme, Semantiken, Suche
# ---------------------------------------------------------------------------

OPS = {"+": "⊕", "*": "⊗"}


class Terme:
    def __init__(self):
        self.knoten: list = []   # ('L', name, elem) oder (op, l, r)
        self.index: dict = {}

    def blatt(self, name, elem):
        for i, k in enumerate(self.knoten):
            if k[0] == "L" and k[2] == elem:
                return i
        self.knoten.append(("L", name, elem))
        return len(self.knoten) - 1

    def op(self, o, l, r):
        key = (o, l, r)
        if key not in self.index:
            self.knoten.append(key)
            self.index[key] = len(self.knoten) - 1
        return self.index[key]

    def blatt_p(self, t):
        return self.knoten[t][0] == "L"

    def zeige(self, t, aussen=True):
        k = self.knoten[t]
        if k[0] == "L":
            return k[1]
        s = f"{self.zeige(k[1], False)}{OPS[k[0]]}{self.zeige(k[2], False)}"
        return s if aussen else f"({s})"


class SemB:
    """⊕ gestaltgetragen, ⊗ wertgetragen."""
    name = "B"

    def __init__(self, B: Basis, nmax: int):
        self.B, self.nmax = B, nmax
        self.cache: dict = {}

    def kandidaten(self, o, A, C):
        key = (o, A, C)
        if key in self.cache:
            return self.cache[key]
        B = self.B
        if o == "+":
            S = sadd(A[1], C[1])
            res = [(h, S) for h in range(self.nmax + 1) if B.rep(S, h)]
        else:
            v = B.val(*A) * B.val(*C)
            res = [(h, B.enc(v, h)) for h in range(self.nmax + 1) if v < B.Bn(h)]
        self.cache[key] = res
        return res

    def passt(self, o, A, C, e):
        B = self.B
        if o == "+":
            return e[1] == sadd(A[1], C[1])
        return B.val(*e) == B.val(*A) * B.val(*C)

    # Herkunft (H, G, W) = freie Wahlen, die Horizont, Gestalt, Wert bestimmen
    # Herkunft (H, G, W): Mengen von Kennungen 3i+a, d.h. "Attribut a
    # (0 Horizont, 1 Gestalt, 2 Wert) der freien Wahl an Position i"
    @staticmethod
    def herkunft(o, hl, hr, e, i):
        b = 3 * i
        if o == "+":                      # Gestalt aus den Gestalten
            g = hl[1] | hr[1]
            return (frozenset((b,)), g, g | {b + 2} if len(e[1]) > 1 else g)
        w = hl[2] | hr[2]                 # Wert aus den Werten
        return (frozenset((b,)), w | {b + 1}, w)

    @staticmethod
    def herkunft_fest(o, hl, hr, e, H):
        """(G, W) eines festgelegten Knotens aus der Trageeigenschaft."""
        if o == "+":
            g = hl[1] | hr[1]
            return g, (g | H if len(e[1]) > 1 else g)
        w = hl[2] | hr[2]
        return w | H, w

    @staticmethod
    def grund_bereich(o, hl, hr):
        return hl[1] | hr[1] if o == "+" else hl[2] | hr[2]

    @staticmethod
    def grund_passt(o, hl, hr, hp):
        return hl[1] | hr[1] | hp[1] if o == "+" else hl[2] | hr[2] | hp[2]


class SemA:
    """⊕ wertgetragen, ⊗ gestaltgetragen (Gestaltprodukt über alpha)."""
    name = "A"

    def __init__(self, B: Basis, nmax: int):
        self.B, self.nmax = B, nmax
        self.cache: dict = {}

    def kandidaten(self, o, A, C):
        key = (o, A, C)
        if key in self.cache:
            return self.cache[key]
        B = self.B
        if o == "+":
            v = B.val(*A) + B.val(*C)
            res = [(h, B.enc(v, h)) for h in range(self.nmax + 1) if v < B.Bn(h)]
        else:
            P = B.sprod(A[1], C[1])
            res = [] if P is None else [(h, P) for h in range(self.nmax + 1) if B.rep(P, h)]
        self.cache[key] = res
        return res

    def passt(self, o, A, C, e):
        B = self.B
        if o == "+":
            return B.val(*e) == B.val(*A) + B.val(*C)
        P = B.sprod(A[1], C[1])
        return P is not None and e[1] == P

    @staticmethod
    def herkunft(o, hl, hr, e, i):
        b = 3 * i
        if o == "*":                      # Gestalt aus den Gestalten
            g = hl[1] | hr[1]
            return (frozenset((b,)), g, g | {b + 2} if len(e[1]) > 1 else g)
        w = hl[2] | hr[2]                 # Wert aus den Werten
        return (frozenset((b,)), w | {b + 1}, w)

    @staticmethod
    def herkunft_fest(o, hl, hr, e, H):
        if o == "*":
            g = hl[1] | hr[1]
            return g, (g | H if len(e[1]) > 1 else g)
        w = hl[2] | hr[2]
        return w | H, w

    @staticmethod
    def grund_bereich(o, hl, hr):
        return hl[1] | hr[1] if o == "*" else hl[2] | hr[2]

    @staticmethod
    def grund_passt(o, hl, hr, hp):
        return hl[1] | hr[1] | hp[1] if o == "*" else hl[2] | hr[2] | hp[2]


def gierig_ordnen(T: Terme, phasen):
    """Instanzen so ordnen, dass jede möglichst wenige neue Knoten braucht;
    die Phasen werden nacheinander abgearbeitet."""
    platziert: set = set()

    def neue(t, acc):
        if T.blatt_p(t) or t in platziert or t in acc:
            return
        acc.add(t)
        _, l, r = T.knoten[t]
        neue(l, acc)
        neue(r, acc)

    ergebnis = []
    for phase in phasen:
        rest = [i for i in phase if i not in ergebnis]
        while rest:
            best, bestn, bestacc = None, None, None
            for inst in rest:
                acc: set = set()
                neue(inst[0], acc)
                neue(inst[1], acc)
                if bestn is None or len(acc) < bestn:
                    best, bestn, bestacc = inst, len(acc), acc
            ergebnis.append(best)
            rest.remove(best)
            platziert |= bestacc
    return ergebnis


def _reihenfolge(T: Terme, instanzen):
    """Knoten in Instanzreihenfolge, Kinder vor Eltern, beide Seiten zuletzt.
    Je Position die früher platzierten Instanzpartner (Term, Position|-1)."""
    order: list = []
    pos: dict = {}

    def platziere(t):
        if T.blatt_p(t) or t in pos:
            return
        _, l, r = T.knoten[t]
        platziere(l)
        platziere(r)
        pos[t] = len(order)
        order.append(t)

    for L, R in instanzen:
        for t in (L, R):
            if not T.blatt_p(t):
                _, l, r = T.knoten[t]
                platziere(l)
                platziere(r)
        platziere(L)
        platziere(R)

    def p_of(t):
        return -1 if T.blatt_p(t) else pos[t]

    partner: list = [[] for _ in order]
    for L, R in instanzen:
        if L == R:
            continue
        if T.blatt_p(L) and T.blatt_p(R):
            raise ValueError("Instanz zwischen zwei Blättern")
        spaeter, frueher = (L, R) if p_of(L) > p_of(R) else (R, L)
        partner[pos[spaeter]].append((frueher, p_of(frueher)))
    return order, partner


def suche_einfach(T: Terme, instanzen, sem, budget=BUDGET):
    """Schlichtes Backtracking ohne Rücksprung; nur zur Gegenprobe von suche()."""
    order, partner = _reihenfolge(T, instanzen)
    elem: dict = {t: k[2] for t, k in enumerate(T.knoten) if k[0] == "L"}
    memo: dict = {}
    schritte = [0]

    def dfs(i):
        schritte[0] += 1
        if schritte[0] > budget:
            raise BudgetErschoepft
        if i == len(order):
            return True
        t = order[i]
        o, l, r = T.knoten[t]
        A, C = elem[l], elem[r]
        key = (o, A, C)
        pb = [p for p, _ in partner[i]]
        if key in memo:
            e = memo[key]
            if all(elem[p] == e for p in pb):
                elem[t] = e
                if dfs(i + 1):
                    return True
                del elem[t]
            return False
        if pb:
            e = elem[pb[0]]
            if not all(elem[p] == e for p in pb[1:]) or not sem.passt(o, A, C, e):
                return False
            kand = [e]
        else:
            kand = sem.kandidaten(o, A, C)
        for e in kand:
            elem[t] = e
            memo[key] = e
            if dfs(i + 1):
                return True
        memo.pop(key, None)
        elem.pop(t, None)
        return False

    try:
        return "erfuellbar" if dfs(0) else "unerfuellbar"
    except BudgetErschoepft:
        return "offen"


def suche(T: Terme, instanzen, sem, budget=BUDGET):
    """Vollständige Suche über die Horizonte aller Termknoten mit
    konfliktgesteuertem Rücksprung (CBJ) auf Attributebene.

    Variablen sind nur die frei gewählten Horizonte. Ein Knoten, dessen
    Schlüssel (op, links, rechts) schon belegt ist, übernimmt das Ergebnis
    (Funktionseigenschaft); ein Knoten, dessen Instanzpartner schon belegt
    ist, muss dessen Element annehmen. Solche festgelegten Knoten werden
    zuerst belegt (dynamische Reihenfolge), sonst gilt die statische
    Reihenfolge (Instanz für Instanz, Kinder vor Eltern).

    Zu jedem Element wird festgehalten, welche freien Wahlen seinen
    Horizont, seine Gestalt und seinen Wert bestimmen (Herkunft, als
    Kennungen 3d+a: Attribut a der freien Wahl in Tiefe d). Beispiel (B):
    Eine konstante Gestaltsumme hat in jedem Horizont denselben Wert. Ein
    Fehlschlag liefert die Kennungen, die ihn erzwingen; freie Wahlen ohne
    eigene Kennung darin werden übersprungen (Rücksprung), und hängt er nur
    von Gestalt oder Wert der Wahl ab, scheitern auch alle weiteren
    Kandidaten mit gleicher Gestalt bzw. gleichem Wert. Das bleibt
    vollständig: Jede Herkunftsmenge bestimmt ihr Attribut für jedes Element
    des jeweiligen Wertebereichs, und ein Memo-Eintrag oder ein belegter
    Partner verkleinert den Wertebereich nur. Gegenprobe gegen
    suche_einfach() im Selbsttest.

    Rückgabe: ('erfuellbar', memo, elem, schritte) |
    ('unerfuellbar', leere, None, schritte) | ('offen', leere, None, schritte)."""
    order, _ = _reihenfolge(T, instanzen)
    partner: dict = {t: [] for t in order}
    for L, R in instanzen:
        if L == R:
            continue
        if T.blatt_p(L) and T.blatt_p(R):
            raise ValueError("Instanz zwischen zwei Blättern")
        if not T.blatt_p(L) and R not in partner[L]:
            partner[L].append(R)
        if not T.blatt_p(R) and L not in partner[R]:
            partner[R].append(L)
    info = [(t,) + tuple(T.knoten[t]) + (tuple(partner[t]),) for t in order]

    leer0 = frozenset()
    elem: dict = {}
    herk: dict = {}     # Term -> (H, G, W): Herkunft von Horizont, Gestalt, Wert
    for t, k in enumerate(T.knoten):
        if k[0] == "L":
            elem[t] = k[2]
            herk[t] = (leer0, leer0, leer0)
    memo: dict = {}     # (op, A, C) -> (Element, Eigentümer-Term)
    schritte = [0]
    leer: list = []

    def voll(t):
        h = herk[t]
        return h[0] | h[1] | h[2]

    def ungleich(t1, t2):
        """Gründe dafür, dass zwei belegte Knoten verschiedene Elemente haben."""
        if elem[t1][0] != elem[t2][0]:
            return herk[t1][0] | herk[t2][0]
        return herk[t1][1] | herk[t2][1]

    def kleiner(a, b):
        return a if len(a) <= len(b) else b

    def waehle():
        erst = None
        for nx in info:
            t, o, l, r, ps = nx
            if t in elem or l not in elem or r not in elem:
                continue
            if erst is None:
                erst = nx
            for p in ps:
                if p in elem:
                    return nx
            if (o, elem[l], elem[r]) in memo:
                return nx
        return erst

    sys.setrecursionlimit(max(10000, 4 * len(order) + 100))

    def dfs(d):
        schritte[0] += 1
        if schritte[0] > budget:
            raise BudgetErschoepft
        nx = waehle()
        if nx is None:
            return True
        t, o, l, r, ps = nx
        A, C = elem[l], elem[r]
        key = (o, A, C)
        belegt = [p for p in ps if p in elem]
        if key in memo:
            e, tw = memo[key]
            _, lw, rw = T.knoten[tw]
            K = voll(l) | voll(r) | voll(lw) | voll(rw)
            hw = herk[tw]
            H = hw[0] | K
            Gs, Ws = sem.herkunft_fest(o, herk[l], herk[r], e, H)
            elem[t] = e
            herk[t] = (H, kleiner(hw[1] | K, Gs), kleiner(hw[2] | K, Ws))
            for p in belegt:
                if elem[p] != e:
                    grund = ungleich(t, p)
                    del elem[t], herk[t]
                    return grund
            res = dfs(d + 1)
            if res is True:
                return True
            del elem[t], herk[t]
            return res
        if belegt:
            p0 = belegt[0]
            e = elem[p0]
            for p in belegt[1:]:
                if elem[p] != e:
                    return ungleich(p0, p)
            if not sem.passt(o, A, C, e):
                if not sem.kandidaten(o, A, C) and len(leer) < 5 and key not in leer:
                    leer.append(key)
                return sem.grund_passt(o, herk[l], herk[r], herk[p0])
            hp = herk[p0]
            Gs, Ws = sem.herkunft_fest(o, herk[l], herk[r], e, hp[0])
            elem[t] = e
            herk[t] = (hp[0], kleiner(hp[1], Gs), kleiner(hp[2], Ws))
            memo[key] = (e, t)
            res = dfs(d + 1)
            if res is True:
                return True
            del memo[key], elem[t], herk[t]
            return res
        kand = sem.kandidaten(o, A, C)
        if not kand and len(leer) < 5 and key not in leer:
            leer.append(key)
        konflikt: set = set()
        eigen = (3 * d, 3 * d + 1, 3 * d + 2)
        verbot: list = []   # (Attribute, Werte): so belegte Kandidaten scheitern sicher
        for e in kand:
            attr = (e[0], e[1], None)
            if verbot:
                attr = (e[0], e[1], sem.B.val(*e))
                if any(all(attr[a] == w for a, w in zip(aa, ww)) for aa, ww in verbot):
                    continue
            elem[t] = e
            herk[t] = sem.herkunft(o, herk[l], herk[r], e, d)
            memo[key] = (e, t)
            res = dfs(d + 1)
            if res is True:
                return True
            aa = [a for a in range(3) if eigen[a] in res]
            if not aa:
                del memo[key], elem[t], herk[t]
                return res
            konflikt |= res
            if attr[2] is None:
                attr = (e[0], e[1], sem.B.val(*e))
            verbot.append((aa, [attr[a] for a in aa]))
        memo.pop(key, None)
        elem.pop(t, None)
        herk.pop(t, None)
        konflikt.difference_update(eigen)
        return frozenset(konflikt) | sem.grund_bereich(o, herk[l], herk[r])

    try:
        ok = dfs(0)
    except BudgetErschoepft:
        return ("offen", leer, None, schritte[0])
    if ok is True:
        return ("erfuellbar", {k: v[0] for k, v in memo.items()}, dict(elem), schritte[0])
    return ("unerfuellbar", leer, None, schritte[0])


def pruefe_zeugen(T: Terme, instanzen, sem, memo) -> bool:
    """Unabhängige Nachprüfung: Tabellen erfüllen die Trageeigenschaften,
    alle Instanzen gelten bei Auswertung über die Tabellen."""
    B = sem.B
    for (o, A, C), e in memo.items():
        if not B.rep(e[1], e[0]) or e[0] > sem.nmax:
            return False
        if not sem.passt(o, A, C, e):
            return False

    def ev(t):
        k = T.knoten[t]
        if k[0] == "L":
            return k[2]
        return memo[(k[0], ev(k[1]), ev(k[2]))]

    return all(ev(L) == ev(R) for L, R in instanzen)


def fmt_e(B: Basis, e) -> str:
    return f"({e[0]}|{fmt_c(e[1])}|{fmt_v(B.val(*e))})"


def zeuge_ausgeben(T: Terme, B: Basis, memo, elem, max_zeilen=60):
    """Die benutzten Tabelleneinträge von ⊕ und ⊗, in Termform."""
    gesehen = set()
    zeilen = []
    for t in sorted(elem):
        k = T.knoten[t]
        if k[0] == "L":
            continue
        key = (k[0], elem[k[1]], elem[k[2]])
        if key in gesehen:
            continue
        gesehen.add(key)
        zeilen.append(f"        {T.zeige(t)} = {fmt_e(B, memo[key])}")
    for z in zeilen[:max_zeilen]:
        out(z)
    if len(zeilen) > max_zeilen:
        out(f"        ... ({len(zeilen) - max_zeilen} weitere Einträge)")


# --- Instanzmengen -------------------------------------------------------

def blaetter(T: Terme, B: Basis):
    u = T.blatt("u", (1, (1,)))
    g = T.blatt("g", (B.minhor((0, 1), 50), (0, 1)))
    gs_c = (0, B.b[1] - 1)
    gs = T.blatt("g'", (B.minhor(gs_c, 50), gs_c))
    return u, g, gs


def links(T, a, b, c):
    return (T.op("*", a, T.op("+", b, c)), T.op("+", T.op("*", a, b), T.op("*", a, c)))


def rechts(T, a, b, c):
    return (T.op("*", T.op("+", a, b), c), T.op("+", T.op("*", a, c), T.op("*", b, c)))


def menge_B_S31(T, u, g):
    uu = T.op("+", u, u)
    uuu = T.op("+", uu, u)
    return [rechts(T, u, u, g), rechts(T, uu, u, g), links(T, u, g, g)]


def menge_B_paar(T, u, g):
    uu = T.op("+", u, u)
    return [links(T, g, u, u), links(T, g, uu, u), links(T, u, g, g),
            (T.op("*", u, g), T.op("*", g, u))]


def menge_B_generisch(T, u, g, gs):
    uu = T.op("+", u, u)
    E = []
    for x in (u, g, uu, gs):
        if x not in E:
            E.append(x)
    alle = []
    for a in E:
        for b in E:
            for c in E:
                alle.append(links(T, a, b, c))
                alle.append(rechts(T, a, b, c))
    return alle


def menge_A_kette(T, B: Basis, u, g, kmax, mmax):
    """a ⊗ (e_m ⊕ u) = (a ⊗ e_m) ⊕ (a ⊗ u) für a = k (1..kmax) und a = g."""
    mult = []
    for k in range(1, kmax + 1):
        n = B.minhor((k,), 60)
        if n is None:
            continue
        mult.append(u if k == 1 else T.blatt(f"k{k}", (n, (k,))))
    mult.append(g)
    e = u
    inst = []
    for _m in range(1, mmax + 1):
        for a in mult:
            inst.append(links(T, a, e, u))
        e = T.op("+", e, u)
    return inst, len(mult) - 1


# ---------------------------------------------------------------------------
# Hauptprogramm
# ---------------------------------------------------------------------------

def kurz(status: str) -> str:
    return {"erfuellbar": "E", "unerfuellbar": "U", "offen": "?"}.get(status, "-")


def kern(T: Terme, inst, sem, budget=200_000):
    """Unerfüllbarer Kern (bezüglich N_max) durch schrittweises Einfügen mit
    Bisektion (QuickXplain-artig): Jede Runde sucht das kürzeste Präfix der
    restlichen Instanzen, das zusammen mit dem bisherigen Kern unerfüllbar
    ist; dessen letzte Instanz gehört zum Kern. Danach Minimalitätsprobe:
    ohne jede einzelne Kerninstanz muss die Menge erfüllbar sein.
    Rückgabe: (Kern, minimal bestätigt?, Operationen ohne Horizont)."""
    def unerf(menge):
        return suche(T, gierig_ordnen(T, [menge]), sem, budget)[0] == "unerfuellbar"

    def groesse(inst1):
        acc: set = set()
        stapel = list(inst1)
        while stapel:
            t = stapel.pop()
            if T.blatt_p(t) or t in acc:
                continue
            acc.add(t)
            stapel.extend(T.knoten[t][1:])
        return len(acc)

    core: list = []
    rest = sorted(inst, key=groesse)   # kleine Instanzen zuerst: kleine Kerne
    while not (core and unerf(core)):
        if not rest:
            break
        lo, hi = 1, len(rest)
        while lo < hi:
            mid = (lo + hi) // 2
            if unerf(core + rest[:mid]):
                hi = mid
            else:
                lo = mid + 1
        core.append(rest[lo - 1])
        rest = rest[:lo - 1]
    minimal = all(suche(T, gierig_ordnen(T, [[y for y in core if y != x]]), sem, budget)[0]
                  == "erfuellbar" for x in core) if len(core) > 1 else True
    leer = suche(T, gierig_ordnen(T, [core]), sem, budget)[1]
    return core, minimal, leer


def lauf_menge(titel, T, inst, sem, B, phasen=None):
    t0 = time.time()
    geordnet = gierig_ordnen(T, phasen if phasen else [inst])
    status, info, elem, schritte = suche(T, geordnet, sem)
    dt = time.time() - t0
    zus = f"{len(inst)} Instanzen, {schritte} Suchknoten, {dt:.1f} s"
    nk = None
    if status == "erfuellbar":
        ok = pruefe_zeugen(T, geordnet, sem, info)
        out(f"    {titel}: ERFÜLLBAR ({zus}); Zeuge nachgeprüft: {'ja' if ok else 'NEIN (Fehler!)'}")
        zeuge_ausgeben(T, B, info, elem)
    elif status == "unerfuellbar":
        out(f"    {titel}: unerfüllbar für alle Horizonte <= {sem.nmax} ({zus})")
        k, minimal, leer = kern(T, geordnet, sem)
        nk = len(k)
        out(f"        {'minimaler ' if minimal else ''}unerfüllbarer Kern ({nk} Instanzen"
            f"{'' if minimal else ', Minimalität nicht bestätigt'}):")
        for L, R in k:
            out(f"          {T.zeige(L)} = {T.zeige(R)}")
        for (o, A, C) in leer:
            out(f"          dabei ohne Horizont <= {sem.nmax}: {fmt_e(B, A)} {OPS[o]} {fmt_e(B, C)}")
        return status, bool(leer), nk
    else:
        out(f"    {titel}: OFFEN, Budget {BUDGET} erschöpft ({zus})")
    return status, False, nk


def selbsttest(N=8):
    """CBJ-Suche gegen schlichtes Backtracking bei kleinem N_max."""
    gleich = verschieden = offen = 0
    for name, formel, f, _ in FAMILIEN:
        B = Basis(name, formel, f, N)
        T = Terme()
        u, g, gs = blaetter(T, B)
        mengen = [(SemB(B, N), menge_B_S31(T, u, g)), (SemB(B, N), menge_B_paar(T, u, g)),
                  (SemB(B, N), [links(T, a, b, c) for a in (u, g) for b in (u, g) for c in (u, g)]
                   + [rechts(T, a, b, c) for a in (u, g) for b in (u, g) for c in (u, g)])]
        if all(strukturkonstanten(B, 1, d)["typ"] == "eindeutig_N" for d in range(1, 4)):
            TA = Terme()
            uA, gA, _ = blaetter(TA, B)
            mengen.append((SemA(B, N), menge_A_kette(TA, B, uA, gA, 3, 2)[0], TA))
        for m in mengen:
            sem, inst = m[0], m[1]
            TT = m[2] if len(m) > 2 else T
            geo = gierig_ordnen(TT, [inst])
            a = suche(TT, geo, sem, 10 ** 7)[0]
            b = suche_einfach(TT, geo, sem, 1_000_000)
            if b == "offen":
                offen += 1
            elif a == b:
                gleich += 1
            else:
                verschieden += 1
                out(f"   ABWEICHUNG: {name}, {len(inst)} Instanzen: CBJ {a}, schlicht {b}")
    out(f"0. Selbsttest (N_max={N}): CBJ-Suche und schlichtes Backtracking stimmen in {gleich} Fällen "
        f"überein, {verschieden} Abweichungen; schlicht nicht zu Ende gerechnet (Budget): {offen}")
    return verschieden == 0


def main():
    t_start = time.time()
    out("Seitentreue für allgemeine Basisfolgen — experiments_basen.py, 03.12.2026")
    out(f"Parameter: N_ALG={N_ALG}, N_REP={N_REP}, K={K_ADD}, Grad<={DEG_ADD}, "
        f"d,e<={DE_MAX}, Budget={BUDGET} Suchknoten je Menge")
    out("Notation: Element (h|Gestalt|Wert); X^d steht für das Gewicht W_h(d).")
    out("Zeugensuche: E = erfüllbar (Zeuge), U = unerfüllbar für alle Horizonte <= N_max, "
        "? = Budget erschöpft, - = entfällt")
    selbsttest()
    uebersicht = []

    for name, formel, f, nmax in FAMILIEN:
        B = Basis(name, formel, f, nmax)
        out()
        out("=" * 78)
        out(f"{name}: b_j = {formel};  b_1..b_12 = {B.b[1:13]};  N_max = {nmax}")
        out("=" * 78)

        # 1. Spaltung
        sp = spaltung(B)
        zt = z_total(B)
        if sp:
            n, c, w0, w1 = sp
            sp_txt = f"ja: c={fmt_c(c)}, V_{n}={w0}, V_{n + 1}={w1}"
        else:
            sp_txt = "nein (W_n(d) hängt für n <= 31 nicht von n ab)"
        zt_txt = "ja (b monoton)" if zt is None else f"nein: b_{zt}={B.b[zt]} > b_{zt + 1}={B.b[zt + 1]}"
        out(f"1. Spaltung: {sp_txt}.  Z überall definiert: {zt_txt}")

        # 2. Gestalt-⊕ total?
        nr, tot, fail = summe_total(B, K_ADD, DEG_ADD)
        nr3, tot3, fail3 = summe_total(B, 3, DEG_ADD)
        br = summe_total_brute(B, 3, DEG_ADD)
        assert (nr3, tot3, fail3) == br, (name, (nr3, tot3, fail3), br)
        zeuge = summe_zeuge(B, K_ADD)
        anteil = fail / tot
        z_txt = f"; z.B. {fmt_c(zeuge)} ⊕ {fmt_c(zeuge)} in keinem H_n" if zeuge else ""
        out(f"2. Gestalt-⊕: {nr} darstellbare Gestalten (Koeff.<= {K_ADD}, Grad<= {DEG_ADD}), "
            f"Summe nicht darstellbar (n<= {N_REP}) bei {fail}/{tot} Paaren = {anteil:.4f}{z_txt}"
            f"  [Gegenprobe K=3 vollständig: {fail3}/{tot3} ok]")
        summe_tot = fail == 0

        # 3. Gestaltprodukt
        out(f"3. Gestaltprodukt W(d)W(e) = sum alpha_k W(k), geprüft auf n = d+e .. {N_ALG}:")
        typen = []
        erster_fehler = None
        for d in range(1, DE_MAX + 1):
            for e in range(d, DE_MAX + 1):
                r = strukturkonstanten(B, d, e)
                typen.append(r["typ"])
                if r["typ"] == "eindeutig_N":
                    txt = f"{fmt_alpha(r['alpha'])}  (gilt ab n={r['ab']})"
                elif r["typ"] == "eindeutig_nicht_N":
                    txt = "eindeutig, aber alpha nicht in N: " + ", ".join(str(a) for a in r["alpha"])
                elif r["typ"] == "unloesbar":
                    txt = f"NICHT abgeschlossen (lineares System unlösbar, Rang {r['rang']})"
                elif r["typ"] == "mehrdeutig_N":
                    txt = f"nicht eindeutig (Rang {r['rang']} < {d + e + 1}); eine Lösung in N: {fmt_alpha(r['alpha'])}"
                elif r["typ"] == "mehrdeutig_ohne_N":
                    txt = f"nicht eindeutig (Rang {r['rang']}), aber KEINE Lösung in N"
                else:
                    txt = f"nicht eindeutig (Rang {r['rang']}), Suche in N offen"
                if r["typ"] != "eindeutig_N" and erster_fehler is None:
                    erster_fehler = (d, e, r["typ"])
                out(f"     W{d}·W{e} = {txt}")
        if all(t == "eindeutig_N" for t in typen):
            prod_txt = "abgeschlossen (eindeutig, alpha in N)"
            prod_ok = True
        elif all(t in ("eindeutig_N", "mehrdeutig_N") for t in typen):
            prod_txt = "abgeschl., nicht eindeutig"
            prod_ok = False
        else:
            d, e, t = erster_fehler
            prod_txt = {"unloesbar": "nicht abgeschl.",
                        "eindeutig_nicht_N": "alpha nicht in N",
                        "mehrdeutig_ohne_N": "nicht abgeschl. (in N)",
                        "mehrdeutig_offen": "offen"}.get(t, t) + f" ({d},{e})"
            prod_ok = False
        out(f"   => {prod_txt}")

        # 4. Zeugensuche
        out(f"4. Zeugensuche, alle Horizonte <= N_max = {nmax}")
        T = Terme()
        u, g, gs = blaetter(T, B)
        out(f"   Blätter: u={fmt_e(B, T.knoten[u][2])}, g={fmt_e(B, T.knoten[g][2])}, "
            f"g'={fmt_e(B, T.knoten[gs][2])}" + ("  (g' = g)" if gs == g else ""))
        out("   Fall (B): ⊕ gestaltgetragen, ⊗ wertgetragen"
            + ("" if summe_tot else "  [Gestalt-⊕ nicht total: Fall (B) als System leer, "
               "hier nur die Instanzen mit partiellen Operationen]"))
        semB = SemB(B, nmax)
        s31 = menge_B_S31(T, u, g)
        paar = menge_B_paar(T, u, g)
        gen = menge_B_generisch(T, u, g, gs)
        rB1, l1, k1 = lauf_menge("(i)   S31, 3 Instanzen", T, s31, semB, B)
        rB2, l2, k2 = lauf_menge("(ii)  Paar: 3 links + u⊗g=g⊗u", T, paar, semB, B)
        rB3, l3, k3 = lauf_menge("(iii) alle links/rechts über E={u,g,u⊕u,g'}", T, gen, semB, B,
                             phasen=[[i for i in gen if i in s31],
                                     [i for i in gen if i in paar], gen])
        if name == "Fakultät":
            kontrolle = rB1 == "unerfuellbar" and rB2 == "unerfuellbar"
            out(f"   KONTROLLE Fakultät: (i) und (ii) unerfüllbar wie in Lean bewiesen: "
                f"{'bestanden' if kontrolle else 'NICHT BESTANDEN — Suche fehlerhaft'}")
        out("   Fall (A): ⊕ wertgetragen, ⊗ gestaltgetragen")
        if prod_ok:
            semA = SemA(B, nmax)
            TA = Terme()
            uA, gA, _ = blaetter(TA, B)
            ia, na = menge_A_kette(TA, B, uA, gA, 3, 2)
            rA1, _, _ = lauf_menge(f"(a) Kette k<=3 ({na} Konstanten), m<=2, + g", TA, ia, semA, B)
            TA2 = Terme()
            uA, gA, _ = blaetter(TA2, B)
            ib, nb = menge_A_kette(TA2, B, uA, gA, 6, 5)
            rA2, _, _ = lauf_menge(f"(b) Kette k<=6 ({nb} Konstanten), m<=5, + g", TA2, ib, semA, B)
            a_txt = kurz(rA1) + "/" + kurz(rA2)
        else:
            out("    entfällt: kein eindeutiges Gestaltprodukt mit alpha in N")
            a_txt = "-/-"
        b_txt = "/".join(kurz(x) + (f"{kx}" if kx else "") + ("*" if lx else "")
                         for x, lx, kx in ((rB1, l1, k1), (rB2, l2, k2), (rB3, l3, k3)))
        uebersicht.append((name, formel, "ja" if sp else "nein",
                           "ja" if summe_tot else f"nein ({anteil:.2f})", prod_txt,
                           b_txt, a_txt, nmax))

    out()
    out("=" * 78)
    out("5. Übersicht")
    out("=" * 78)
    out("(B) = Mengen (i)/(ii)/(iii), (A) = Ketten (a)/(b); E erfüllbar, U unerfüllbar (Horizonte <= N_max),")
    out("? Budget, - entfällt; Zahl nach U = Größe des minimalen unerfüllbaren Kerns;")
    out("* = im Kern kommt eine Operation vor, deren Ergebnis keinen Horizont <= N_max hat.")
    out("Gestalt-⊕ total: in Klammern Anteil der Paare ohne darstellbare Summe.")
    kopf = ("Familie", "b_j", "Spaltung", "Gestalt-⊕ total", "Gestaltprodukt", "(B) i/ii/iii", "(A) a/b", "N_max")
    breiten = [max(len(str(z[i])) for z in uebersicht + [kopf]) for i in range(len(kopf))]
    out(" | ".join(str(k).ljust(w) for k, w in zip(kopf, breiten)))
    out("-+-".join("-" * w for w in breiten))
    for z in uebersicht:
        out(" | ".join(str(k).ljust(w) for k, w in zip(z, breiten)))
    out()
    out(f"Laufzeit gesamt: {time.time() - t_start:.1f} s")

    os.makedirs(os.path.dirname(AUSGABE), exist_ok=True)
    with open(AUSGABE, "w", encoding="utf-8") as fh:
        fh.write("\n".join(ZEILEN) + "\n")


if __name__ == "__main__":
    main()
