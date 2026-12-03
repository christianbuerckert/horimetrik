# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Christian Felix Bürckert (siehe programme/LICENSE)
"""Einbettung in bekannte Mathematik (einbettung.md), 03.12.2026.

Vier Prüfblöcke, Rahmen und Bezeichnungen wie in basen.md:
  Basisfolge b_1, b_2, ... (b_j >= 2), Horizont H_n, B_n = b_1 ... b_n,
  Gewicht W_n(d) = b_n b_{n-1} ... b_{n-d+1}, Gestalt c_d = a_{n-d},
  V_n(c) = sum_d c_d W_n(d), darstellbar: c_d < b_{n-d} (d < n), sonst 0.

A. Ordinalzahlen. Gestaltordnung = Ordnung der Ordinalzahlen sum ω^d c_d
   (höchster verschiedener Koeffizient entscheidet). Exhaustiv: Wertordnung
   auf H_n = Gestaltordnung; V_n(c) = #{c' in H_n : c' < c}. Dazu die
   Varianten über mehrere Horizonte.
B. Goodstein-Folgen. Schritt (n, c) -> (n+1, c), dann Wert - 1 in H_{n+1}.
   Sprungsimulation über die (bewiesene) Rekursion
       F_0(n) = n+1,  F_d(n) = F_{d-1}^{b_{n+2-d}}(n)   (d >= 1),
   Endhorizont von (n, c) = F_D^{c_D} ∘ ... ∘ F_1^{c_1} ∘ F_0^{c_0}(n),
   Länge = Endhorizont - Starthorizont (jeder Schritt erhöht n um 1).
   Klassisch schwach (Basis k -> k+1): G_d(k) = G_{d-1}^{k+1}(k).
   Gegenprüfung gegen schrittweise Simulation. Große Zahlen werden ab
   2^65536 als Turm E_t(x) = 2^2^...^x (t Zweien) genähert.
C. Myrvold–Ruskey. Reste von unrank(N, r) = Gestalt von r in H_{N-1} des
   Fakultätssystems; führende Null und Umcodierung als Permutationen.
D. q-Basen. |H_n|, Gewichte als Zählungen injektiver linearer Abbildungen
   bzw. Fahnen (exhaustiv über F_q, q = 2, 3, 4), Strukturkonstanten
   W_n(d) W_n(e) = sum_k λ_k W_n(d+e-k) exakt gelöst und mit
   λ_k = α^k q^{(d-k)(e-k)} [d k]_q [e k]_q [k]_q! verglichen, für
   b_n = α + q b_{n-1}.

Aufruf: python3 -I programme/experiments_einbettung.py
Ausgabe: stdout und daten/einbettung/ergebnisse.txt
"""

from __future__ import annotations

import bisect
import math
import os
import time
from fractions import Fraction
from itertools import product

HIER = os.path.dirname(os.path.abspath(__file__))
AUSGABE = os.path.normpath(os.path.join(HIER, "..", "daten", "einbettung", "ergebnisse.txt"))

ZEILEN: list[str] = []


def out(s: str = "") -> None:
    print(s, flush=True)
    ZEILEN.append(s)


def kopf(titel: str) -> None:
    out()
    out("=" * 78)
    out(titel)
    out("=" * 78)


def fib(k: int) -> int:
    a, b = 0, 1
    for _ in range(k):
        a, b = b, a + b
    return a


def norm(c) -> tuple:
    c = list(c)
    while c and c[-1] == 0:
        c.pop()
    return tuple(c)


def fmt_c(c: tuple) -> str:
    if not c:
        return "0"
    teile = []
    for d in range(len(c) - 1, -1, -1):
        x = c[d]
        if x == 0:
            continue
        if d == 0:
            teile.append(str(x))
        else:
            mon = "X" if d == 1 else f"X^{d}"
            teile.append(mon if x == 1 else f"{x}{mon}")
    return "+".join(teile)


class Folge:
    """Basisfolge mit Gewichten (Indizes ab 1)."""

    def __init__(self, name, f, lim=60):
        self.name = name
        self.b = [0] + [f(j) for j in range(1, lim + 1)]

    def W(self, n, d):
        p = 1
        for j in range(n - d + 1, n + 1):
            p *= self.b[j]
        return p

    def Bn(self, n):
        return self.W(n, n)

    def gestalten(self, n):
        """Alle in H_n darstellbaren Gestalten (als Tupel der Länge n)."""
        return product(*[range(self.b[n - d]) for d in range(n)])

    def val(self, n, c):
        return sum(x * self.W(n, d) for d, x in enumerate(c))

    def enc(self, v, n):
        c = []
        for d in range(n):
            base = self.b[n - d]
            c.append(v % base)
            v //= base
        assert v == 0
        return c


# ===========================================================================
# A. Ordinalzahlen
# ===========================================================================

def ordkey(c):
    """Schlüssel der Gestaltordnung: höchster Koeffizient zuerst."""
    c = norm(c)
    return (len(c), tuple(reversed(c)))


def block_A():
    kopf("A. Ordinalzahlen: Wertordnung und Gestaltordnung")
    fam = [
        ("j+1", lambda j: j + 1), ("j+2", lambda j: j + 2), ("2j", lambda j: 2 * j),
        ("2^j", lambda j: 2 ** j), ("(j+1)^2", lambda j: (j + 1) ** 2),
        ("[j+1]_2", lambda j: 2 ** (j + 1) - 1), ("[j+1]_3", lambda j: (3 ** (j + 1) - 1) // 2),
        ("Fibonacci F_{j+2}", lambda j: fib(j + 2)), ("10", lambda j: 10),
        ("2,3,2,3,...", lambda j: 2 if j % 2 else 3), ("3,2,3,2,...", lambda j: 3 if j % 2 else 2),
    ]
    out("Je Familie alle n mit B_n <= 300000. Prüfungen je Horizont n:")
    out("  (1) Sortierung nach Wert = Sortierung nach Gestaltordnung (exhaustiv)")
    out("  (2) V_n(c) = #{c' in H_n : c' <_ω c}")
    out("  (2') V_n(c) = #{c' in H_m für ein m <= n : c' <_ω c}  (Vereinigung früherer Horizonte)")
    out("  (3) Horizontübergreifend: V_n(c) < V_m(c') <=> c <_ω c' für alle n, m <= n_max?")
    out("  (3') Einseitig: n <= m und c <_ω c' => V_n(c) < V_m(c')?  ((3)/(3'): alle Horizonte mit B_n <= 50000)")
    out()
    for name, f in fam:
        F = Folge(name, f, 40)
        ns = [n for n in range(0, 40) if F.Bn(n) <= 300_000]
        ok1 = ok2 = True
        ok2s, bsp2s = True, None
        union = set()
        bsp3 = None
        bsp3s = None
        hor = {}  # n -> (ordkeys sortiert, Gestalten, Werte) für (3), (3')
        for n in ns:
            gs = [tuple(g) for g in F.gestalten(n)]
            vals = {g: F.val(n, g) for g in gs}
            nach_wert = sorted(gs, key=lambda g: vals[g])
            nach_ord = sorted(gs, key=ordkey)
            if nach_wert != nach_ord:
                ok1 = False
            # (2): Rang in der Gestaltordnung = Wert
            for r, g in enumerate(nach_ord):
                if vals[g] != r:
                    ok2 = False
                    break
            # (2'): Vereinigung der Horizonte <= n
            union |= {norm(g) for g in gs}
            if ok2s:
                ul = sorted(union, key=ordkey)
                rang = {g: i for i, g in enumerate(ul)}
                for g in gs:
                    if rang[norm(g)] != vals[g]:
                        ok2s = False
                        bsp2s = (n, norm(g), vals[g], rang[norm(g)])
                        break
            if F.Bn(n) <= 50_000:
                hor[n] = ([ordkey(g) for g in nach_ord], [norm(g) for g in nach_ord],
                          [vals[g] for g in nach_ord])
        # (3), (3'): Gegenbeispiel c <_ω c' mit V_{n1}(c) >= V_{n2}(c'). Weil auf H_{n2} Wert- und
        # Gestaltordnung übereinstimmen, genügt der Nachfolger von c in H_{n2}.
        paare = sorted(((n1, n2) for n1 in hor for n2 in hor if n1 != n2), key=lambda p: (p[0] + p[1], p))
        for n1, n2 in paare:
            k1, g1, w1 = hor[n1]
            k2, g2, w2 = hor[n2]
            for kk, c, v in zip(k1, g1, w1):
                i = bisect.bisect_right(k2, kk)
                if i < len(k2) and w2[i] <= v:
                    bsp = (n1, c, v, n2, g2[i], w2[i])
                    if bsp3 is None:
                        bsp3 = bsp
                    if n1 < n2 and bsp3s is None:
                        bsp3s = bsp
                    break
            if bsp3 is not None and bsp3s is not None:
                break
        txt3 = ("stimmt" if bsp3 is None else
                f"falsch, z.B. ({bsp3[0]},{fmt_c(bsp3[1])}) Wert {bsp3[2]} vs ({bsp3[3]},{fmt_c(bsp3[4])}) Wert {bsp3[5]}")
        txt2s = "stimmt" if ok2s else (f"falsch ab n={bsp2s[0]}: c={fmt_c(bsp2s[1])}, V={bsp2s[2]}, "
                                       f"Rang in der Vereinigung {bsp2s[3]}")
        out(f"  {name:18s} n=0..{ns[-1]:2d}: (1) {'stimmt' if ok1 else 'FALSCH'}, "
            f"(2) {'stimmt' if ok2 else 'FALSCH'}, (2') {txt2s}")
        out(f"  {'':18s} (3) {txt3}")
        txt3s = ("stimmt" if bsp3s is None else
                 f"falsch, z.B. ({bsp3s[0]},{fmt_c(bsp3s[1])}) Wert {bsp3s[2]} vs ({bsp3s[3]},{fmt_c(bsp3s[4])}) Wert {bsp3s[5]}")
        out(f"  {'':18s} (3') {txt3s}")
    out()
    out("Lesart: (1) und (2) gelten für jede Basisfolge in jedem einzelnen Horizont (gemischte")
    out("Basis = lexikographisch von vorn). (2') braucht H_m ⊆ H_n (m <= n), also monotones b.")
    out("Zählt man über alle Horizonte, ist die Menge für Grad >= 1 unendlich (c_0 unbeschränkt).")
    out("(3) scheitert an der Spaltung (Z ändert den Wert); bei b = 10 gibt es keine Spaltung.")
    out("(3') folgt aus (1), wenn W_n(d) in n nicht fällt (b monoton): V_n(c) <= V_m(c) < V_m(c').")


# ===========================================================================
# B. Goodstein-Folgen
# ===========================================================================

EXACT_BITS = 1 << 16
LOOPMAX = 200_000


class Gross:
    """Näherung E_t(x) = 2^2^...^x mit t Zweien (t >= 1). t = -1: riesig."""
    __slots__ = ("t", "x")

    def __init__(self, t, x):
        self.t, self.x = t, x


RIESIG = Gross(-1, 0.0)


def riesig(a):
    return isinstance(a, Gross) and a.t == -1


def lg_int(v: int) -> float:
    b = v.bit_length()
    if b <= 1000:
        return math.log2(v)
    s = b - 64
    return math.log2(v >> s) + s


def mk(t, x):
    while x > 1e300:
        x = math.log2(x)
        t += 1
    return Gross(t, x)


def normz(v):
    if isinstance(v, int) and v.bit_length() > EXACT_BITS:
        return mk(1, lg_int(v))
    return v


def key(a):
    if isinstance(a, int):
        return (0, a)
    if riesig(a):
        return (math.inf, 0)
    return (a.t, a.x)


def add(a, b):
    if riesig(a) or riesig(b):
        return RIESIG
    if isinstance(a, int) and isinstance(b, int):
        return normz(a + b)
    if isinstance(a, int):
        return b
    if isinstance(b, int):
        return a
    if a.t == 1 and b.t == 1:
        hi, lo = max(a.x, b.x), min(a.x, b.x)
        return mk(1, hi + math.log2(1 + 2.0 ** (lo - hi)))
    return a if key(a) >= key(b) else b


def shift(a, s: int):
    return a + s if isinstance(a, int) else a


def mulc(a, c):
    """a * c, c > 0 (int oder float); int*int exakt."""
    if riesig(a):
        return RIESIG
    if isinstance(a, int):
        if isinstance(c, int):
            if a == 0:
                return 0
            if lg_int(a) + math.log2(c) < EXACT_BITS - 2:
                return a * c
            return mk(1, lg_int(a) + math.log2(c))
        raise TypeError
    if a.t == 1:
        return mk(1, a.x + math.log2(c))
    return a


def pow2(a):
    if riesig(a):
        return RIESIG
    if isinstance(a, int):
        if a <= EXACT_BITS:
            return 1 << a
        if a.bit_length() < 1000:
            return mk(1, float(a))
        return mk(2, lg_int(a))
    if isinstance(a, float):
        return mk(1, a)
    return Gross(a.t + 1, a.x)


def log2v(a):
    """log2 als float oder Gross."""
    if isinstance(a, int):
        return lg_int(a)
    if a.t == 1:
        return a.x
    return Gross(a.t - 1, a.x)


def ap_mul(a, c: float):
    if isinstance(a, int):
        if a.bit_length() < 1000:
            return float(a) * c
        return mk(1, lg_int(a) + math.log2(c))
    if isinstance(a, float):
        return a * c
    return mulc(a, c)


def ap_add(u, v):
    if isinstance(u, float) and isinstance(v, float):
        return u + v
    if isinstance(u, float):
        return v
    if isinstance(v, float):
        return u
    return add(u, v)


def fmt_n(a) -> str:
    if isinstance(a, int):
        return str(a) if a < 10 ** 40 else f"≈2^{lg_int(a):.3f}"
    if riesig(a):
        return "riesig(Turmhöhe nicht darstellbar)"
    if a.t == 1:
        return f"≈2^{a.x:.6g}"
    if a.t == 2:
        return f"≈2^2^{a.x:.4g}"
    if a.t < 10 ** 6:
        return f"≈E_{a.t}({a.x:.3g})"
    return f"≈E_[2^{lg_int(a.t):.1f}]"


class GFam:
    """Goodstein-Familie. Horizont n (bzw. Basis k beim klassischen Fall)."""

    def __init__(self, name, formel, b=None, alpha=None, beta=None, bnum=None, klassisch=False):
        self.name, self.formel, self.klassisch = name, formel, klassisch
        self.b = b
        self.alpha, self.beta = alpha, beta
        self.bnum = bnum
        if klassisch:
            self.A, self.C = 2, 1           # G_1(k) = 2k+1
        elif alpha is not None:
            self.A, self.C = 1 + alpha, alpha + beta   # F_1(n) = n + b_{n+1}
        else:
            self.A = None

    # Anzahl der Iterationen in F_d(v) = F_{d-1}^{cnt}(v)
    def cnt(self, d, v):
        if self.klassisch:
            return add(v, 1)
        return self.bnum(shift(v, 2 - d))

    # Start: Gestalt von m im Horizont n
    def enc(self, m, n):
        c = []
        for d in range(n):
            base = n if self.klassisch else self.b(n - d)
            c.append(m % base)
            m //= base
        if m:
            if self.klassisch:   # klassisch: beliebig viele Stellen zur Basis n
                while m:
                    c.append(m % n)
                    m //= n
            else:
                return None
        return c

    def size(self, n):
        p = 1
        for j in range(1, n + 1):
            p *= self.b(j)
        return p

    def minhor(self, m):
        n = 0
        while self.size(n) <= m:
            n += 1
        return n

    def maxziffer(self, n, e):
        return n - 1 if self.klassisch else self.b(n - e) - 1


def aff_iter(A, C, k, v):
    """k-fache Iteration von v -> A v + C (A >= 2)."""
    if riesig(k) or riesig(v):
        return RIESIG
    if isinstance(k, int) and isinstance(v, int) and k.bit_length() < 900:
        y = (A - 1) * v + C
        est = k * math.log2(A) + lg_int(y)
        if est < EXACT_BITS - 8:
            return (A ** k * y - C) // (A - 1)
        return mk(1, est - math.log2(A - 1))
    lg = ap_add(ap_mul(k, math.log2(A)), log2v(v) if not isinstance(v, int) else lg_int(v))
    return pow2(lg)


def F(fam: GFam, d, v):
    return Fiter(fam, d - 1, fam.cnt(d, v), v)


def Fiter(fam: GFam, d, k, v):
    if riesig(v) or riesig(k):
        return RIESIG
    if d == 0:
        return add(v, k)
    if d == 1 and fam.A is not None:
        return aff_iter(fam.A, fam.C, k, v)
    if isinstance(k, Gross):
        return RIESIG
    i = 0
    while i < k:
        if isinstance(v, Gross) and v.t >= 2 and k - i > 2:
            w = F(fam, d, v)
            i += 1
            if (isinstance(w, Gross) and not riesig(w) and w.t > v.t
                    and abs(w.x - v.x) <= 1e-9 * max(1.0, abs(v.x))):
                return Gross(w.t + (w.t - v.t) * (k - i), w.x)
            v = w
            if riesig(v):
                return RIESIG
            continue
        v = F(fam, d, v)
        i += 1
        if riesig(v):
            return RIESIG
        if i > LOOPMAX:
            return RIESIG
    return v


def laenge_sprung(fam: GFam, n0, c):
    v = n0
    for e, ce in enumerate(c):
        if ce:
            v = Fiter(fam, e, ce, v)
    if isinstance(v, int):
        return v - n0
    return v


def laenge_schritt(fam: GFam, n0, c, cap=300_000):
    """Schrittweise Simulation; None, wenn cap überschritten."""
    c = list(c)
    n = n0
    schritte = 0
    while any(c):
        n += 1
        schritte += 1
        if schritte > cap:
            return None
        if fam.klassisch:
            pass  # Basis wird n, Ziffern < n gelten weiter
        d = next(i for i, x in enumerate(c) if x)
        c[d] -= 1
        for e in range(d):
            c[e] = fam.maxziffer(n, e)
        if not fam.klassisch:
            assert all(c[e] < fam.b(n - e) for e in range(len(c)) if c[e]), "nicht darstellbar"
    return schritte


def lin_bnum(alpha, beta):
    def f(v):
        if isinstance(v, int):
            return alpha * v + beta
        return mulc(v, alpha)
    return f


def bnum_2hoch(v):
    return pow2(v)


def bnum_q2(v):          # 2^{j+1} - 1
    p = pow2(shift(v, 1))
    return p - 1 if isinstance(p, int) else p


def goodstein_familien():
    return [
        GFam("klassisch schwach", "Basis k, Ziffern <= k-1, Gewichte k^d", klassisch=True),
        GFam("Fakultät", "j+1", b=lambda j: j + 1, alpha=1, beta=1, bnum=lin_bnum(1, 1)),
        GFam("verschoben", "j+2", b=lambda j: j + 2, alpha=1, beta=2, bnum=lin_bnum(1, 2)),
        GFam("gerade", "2j", b=lambda j: 2 * j, alpha=2, beta=0, bnum=lin_bnum(2, 0)),
        GFam("exponentiell", "2^j", b=lambda j: 2 ** j, bnum=bnum_2hoch),
        GFam("q-Fakultät q=2", "[j+1]_2 = 2^{j+1}-1", b=lambda j: 2 ** (j + 1) - 1, bnum=bnum_q2),
    ]


def oeis_zeile(werte):
    exakt = []
    for w in werte:
        if isinstance(w, int) and w < 10 ** 40:   # Abbruch beim ersten Glied >= 10^40
            exakt.append(str(w))
        else:
            break
    return ", ".join(exakt) if exakt else "(keine exakten Glieder)"


def block_B():
    kopf("B. Goodstein-Folgen")
    out("Schritt: (n, c) -> (n+1, c), dann Wert - 1 in H_{n+1}. Länge = Anzahl der Schritte bis c = 0")
    out("(Anzahl der Folgenglieder = Länge + 1). Da jeder Schritt n um 1 erhöht, gilt")
    out("Länge = Endhorizont - Starthorizont. Bezeichnung: F_d(n) = Endhorizont von (n, X^d).")
    out()
    out("Rekursion (Beweis: Borgen an Stelle d im Horizont n+1 setzt c_e = b_{n+1-e} - 1 für e < d;")
    out("  F_0^{b_{n+1}-1}(n+1) = F_1(n), danach F_e^{b_{n+1-e}-1}(F_e(n)) = F_e^{b_{n+1-e}}(n)):")
    out("    F_0(n) = n + 1,   F_d(n) = F_{d-1}^{b_{n+2-d}}(n)  (d >= 1),")
    out("    Endhorizont(n, c) = F_D^{c_D} ∘ ... ∘ F_1^{c_1}(n + c_0).")
    out("  Klassisch (Basis k): G_0(k) = k+1, G_d(k) = G_{d-1}^{k+1}(k).")
    out("  Ordinal: Jeder Schritt senkt die Gestalt in der Gestaltordnung (Block A, (1)), Gestalten")
    out("  sind Ordinalzahlen < ω^ω, also endet jede Folge (für jedes monotone b, Z total).")
    out()
    fams = goodstein_familien()
    E = {f.name: f for f in fams}

    # --- B0: Gegenprüfung Sprung vs Schritt
    out("B0. Gegenprüfung Sprungsimulation gegen schrittweise Simulation")
    for fam in fams:
        geprueft = 0
        fehler = []
        for n0 in range(1, 7):
            if fam.klassisch and n0 < 2:
                continue
            for m in range(0, 200):
                c = fam.enc(m, n0)
                if c is None:
                    break
                lj = laenge_sprung(fam, n0, c)
                if not isinstance(lj, int) or lj > 5_000:
                    continue
                ls = laenge_schritt(fam, n0, c, cap=10_000)
                geprueft += 1
                if lj != ls:
                    fehler.append((n0, m, ls, lj))
        out(f"  {fam.name:18s}: {geprueft} Startpaare (n0 <= 6, m < 200, Sprunglänge <= 5000) "
            f"{'alle gleich' if not fehler else 'ABWEICHUNG ' + str(fehler[:3])}")
    out()

    # --- B1: geschlossene Formeln Grad <= 2
    out("B1. Geschlossene Formeln für Grad <= 2 (aus der Rekursion; numerisch gegengeprüft)")
    formeln = {
        "klassisch schwach": [
            ("G_1^c(k)", "2^c (k+1) - 1", lambda n, c: 2 ** c * (n + 1) - 1),
            ("G_2(k)", "(k+1) 2^(k+1) - 1", lambda n, c: (n + 1) * 2 ** (n + 1) - 1)],
        "Fakultät": [
            ("F_1^c(n)", "2^c (n+2) - 2", lambda n, c: 2 ** c * (n + 2) - 2),
            ("F_2(n)", "(n+2) 2^(n+1) - 2", lambda n, c: (n + 2) * 2 ** (n + 1) - 2)],
        "verschoben": [
            ("F_1^c(n)", "2^c (n+3) - 3", lambda n, c: 2 ** c * (n + 3) - 3),
            ("F_2(n)", "(n+3) 2^(n+2) - 3", lambda n, c: (n + 3) * 2 ** (n + 2) - 3)],
        "gerade": [
            ("F_1^c(n)", "3^c (n+1) - 1", lambda n, c: 3 ** c * (n + 1) - 1),
            ("F_2(n)", "(n+1) 9^n - 1", lambda n, c: (n + 1) * 9 ** n - 1)],
    }
    for name, fl in formeln.items():
        fam = E[name]
        for lab, txt, fn in fl:
            ok = True
            for n in range(2, 12):
                for c in range(0, 6):
                    if lab.startswith("G_1") or lab.startswith("F_1"):
                        soll = Fiter(fam, 1, c, n)
                        ist = fn(n, c)
                    else:
                        soll = F(fam, 2, n)
                        ist = fn(n, 0)
                    if soll != ist:
                        ok = False
            out(f"  {name:18s} {lab:9s} = {txt:22s} {'stimmt (n = 2..11)' if ok else 'FALSCH'}")
    out("  allgemein linear b_j = αj+β: F_1(n) = (1+α) n + α+β, also F_1^c(n) = (1+α)^c (n+p) - p mit")
    out("    p = (α+β)/α, und F_2(n) = F_1^{αn+β}(n) = (1+α)^{αn+β} (n+p) - p.")
    out("  b_j = 2^j:        F_1(n) = n + 2^{n+1},      F_2(n) = F_1^{2^n}(n)       (Turm der Höhe ~2^n)")
    out("  b_j = 2^{j+1}-1:  F_1(n) = n + 2^{n+2} - 1,  F_2(n) = F_1^{2^{n+1}-1}(n) (Turm der Höhe ~2^{n+1})")
    out("  Länge von (n, c_0 + c_1 X + c_2 X^2) = F_2^{c_2}(F_1^{c_1}(n + c_0)) - n.")
    out("  In h-Koordinaten (Fakultät h = n+2, klassisch h = k+1, verschoben h = n+3):")
    out("    Fakultät:   h -> 2h für X,  h -> h·2^{h-1} für X^2;   F~_d(h) = F~_{d-1}^{h+1-d}(h)")
    out("    klassisch:  h -> 2h für X,  h -> h·2^h     für X^2;   G~_d(h) = G~_{d-1}^{h}(h)")
    out("    verschoben: h -> 2h für X,  h -> h·2^{h-1} für X^2;  F~_d(h) = F~_{d-1}^{h+1-d}(h) wie Fakultät")
    out()

    # --- B2: X^d-Längen in Abhängigkeit vom Horizont
    out("B2. Länge der Folge ab (n, X^d) = F_d(n) - n")
    for fam in fams:
        for d in (1, 2, 3):
            werte = []
            n_start = 2 if fam.klassisch else d + 1
            for n in range(n_start, n_start + 9):
                v = F(fam, d, n)
                werte.append(v - n if isinstance(v, int) else v)
            out(f"  {fam.name:18s} d={d} ({'k' if fam.klassisch else 'n'} = {n_start}..{n_start + 8}): "
                + ", ".join(fmt_n(w) for w in werte))
    out()

    # --- B3: Startwert m, kleinster Horizont
    out("B3. Länge in Abhängigkeit vom Startwert m, Start im kleinsten darstellenden Horizont")
    out("    (klassisch: Start bei Basis 2, wie üblich)")
    M = 40
    folgen = {}
    for fam in fams:
        werte = []
        for m in range(M):
            if fam.klassisch:
                n0 = 2
            else:
                n0 = fam.minhor(m)
            c = fam.enc(m, n0)
            werte.append(laenge_sprung(fam, n0, c))
        folgen[fam.name] = werte
        out(f"  {fam.name} ({fam.formel}):")
        for i in range(0, M, 8):
            out("    m=" + f"{i:2d}..{i + 7:2d}: " + ", ".join(fmt_n(w) for w in werte[i:i + 8]))
        out(f"    OEIS (exakte Anfangsglieder ab m=0): {oeis_zeile(werte)}")
    out()
    out("    Startgestalten Fakultät (kleinster Horizont):")
    fam = E["Fakultät"]
    zeile = []
    for m in range(M):
        n0 = fam.minhor(m)
        zeile.append(f"{m}:({n0},{fmt_c(norm(fam.enc(m, n0)))})")
    for i in range(0, M, 8):
        out("      " + "  ".join(zeile[i:i + 8]))
    out()

    # --- B4: fester Starthorizont
    out("B4. Fester Starthorizont n0 (alle in H_{n0} darstellbaren m, höchstens 60)")
    for fam in fams:
        for n0 in ((2, 3) if fam.klassisch else (2, 3, 4)):
            werte = []
            for m in range(60):
                c = fam.enc(m, n0)
                if c is None:
                    break
                werte.append(laenge_sprung(fam, n0, c))
            out(f"  {fam.name:18s} n0={n0} (m=0..{len(werte) - 1}): " + ", ".join(fmt_n(w) for w in werte))
            out(f"  {'':18s} OEIS: {oeis_zeile(werte)}")
    out()

    # --- B5: Vergleich
    out("B5. Vergleich der Wachstumsordnungen")
    out("  (a) Gleiche Gestalt, h-Koordinaten: F~_d(h) Fakultät gegen G~_d(h) klassisch")
    fk, kl = E["Fakultät"], E["klassisch schwach"]
    for d in (1, 2, 3):
        teile = []
        for h in range(d + 2, d + 7):
            vf = F(fk, d, h - 2)
            vg = F(kl, d, h - 1)
            vf = shift(vf, 2)
            vg = shift(vg, 1)
            if isinstance(vf, int) and isinstance(vg, int):
                teile.append(f"h={h}: {fmt_n(vf)} / {fmt_n(vg)} (Quot. {vg / vf:.4g})")
            else:
                teile.append(f"h={h}: {fmt_n(vf)} / {fmt_n(vg)}")
        out(f"    d={d}: " + "; ".join(teile))
    out("    Befund: d=1 identisch, d=2 genau Faktor 2 (h·2^{h-1} gegen h·2^h); d=3 gleiche Stufe,")
    out("    Fakultät iteriert F~_2 nur h-2-mal statt h-mal. Allgemein: Hardy-Funktionen zu ω^d mit")
    out("    Fundamentalfolgen ω^d[h] = ω^{d-1}·(h+1-d) (Fakultät) bzw. ω^{d-1}·h (klassisch).")
    out("  (b) Größenordnung je Familie (Länge ab X^d im Horizont n = d+2):")
    for fam in fams:
        teile = []
        for d in (1, 2, 3):
            n = d + 2
            v = F(fam, d, n)
            teile.append(f"X^{d}: {fmt_n(v - n if isinstance(v, int) else v)}")
        out(f"    {fam.name:18s} " + "; ".join(teile))
    out("    Lineare Basen: X^d liegt auf Stufe f_d (X: linear/affin, X^2: exponentiell, X^3: Turm).")
    out("    Exponentielle Basen: eine Stufe höher (X: exponentiell, X^2: Turm der Höhe ~2^n, X^3: jenseits).")


# ===========================================================================
# C. Myrvold–Ruskey
# ===========================================================================

def mr_unrank(N, r, gespiegelt=False):
    pi = list(range(N))
    reste = []
    while N > 0:
        i = r % N
        reste.append(i)
        j = N - 1 - i if gespiegelt else i
        pi[N - 1], pi[j] = pi[j], pi[N - 1]
        r //= N
        N -= 1
    return pi, reste


def komp(p, q):
    return [p[q[i]] for i in range(len(q))]


def inv(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return r


def oben(p):
    return list(p) + [len(p)]


def unten(p):
    return [0] + [x + 1 for x in p]


def block_C():
    kopf("C. Myrvold–Ruskey (Unranking, lineare Zeit)")
    fak = Folge("j+1", lambda j: j + 1, 12)
    out("unrank(N, r, π): falls N > 0: tausche π[N-1] mit π[r mod N]; unrank(N-1, ⌊r/N⌋, π); Start π = id.")
    out("Gespiegelte Variante: tausche π[N-1] mit π[N-1-(r mod N)] (Rest 0 = kein Tausch).")
    gesamt = 0
    ok = True
    for N in range(1, 9):
        n = N - 1
        perms = set()
        for r in range(math.factorial(N)):
            pi, reste = mr_unrank(N, r)
            c = fak.enc(r, n) + [0]
            gesamt += 1
            if reste != c:
                ok = False
            perms.add(tuple(pi))
        if len(perms) != math.factorial(N):
            ok = False
    out(f"  Reste (r mod N, ⌊r/N⌋ mod (N-1), ...) = (c_0, ..., c_{{n-1}}, 0) der Gestalt von r in H_n, N = n+1:")
    out(f"    {'stimmt' if ok else 'FALSCH'} für alle N <= 8 und alle r < N! ({gesamt} Fälle); unrank ist bijektiv.")
    out("  Also: Schritt d tauscht die Positionen n-d und c_d (Original) bzw. n-d und n-d-c_d (gespiegelt);")
    out("  π = (n c_0)(n-1 c_1) ... (1 c_{n-1}) als Produkt von Transpositionen auf Positionen.")
    out()

    def teste(gespiegelt, modus):
        """modus 'null': gleiche Gestalt in H_{n+1}; 'wert': gleicher Wert in H_{n+1}."""
        erg = {}
        for N in range(1, 8):
            n = N - 1
            paare = []
            for r in range(math.factorial(N)):
                pi, _ = mr_unrank(N, r, gespiegelt)
                c = fak.enc(r, n)
                if modus == "null":
                    r2 = fak.val(n + 1, c + [0])
                else:
                    r2 = r
                pi2, _ = mr_unrank(N + 1, r2, gespiegelt)
                paare.append((r, pi, pi2))
            for hyp in ("π' = π mit Fixpunkt oben (N)", "π' = Verschiebung, Fixpunkt 0",
                        "π' = ι_oben(π)∘τ, τ fest", "π' = τ∘ι_oben(π), τ fest",
                        "π' = ι_unten(π)∘τ, τ fest", "π' = τ∘ι_unten(π), τ fest"):
                treffer = 0
                tau = None
                for (r, pi, pi2) in paare:
                    if hyp.startswith("π' = π mit"):
                        t = pi2 == oben(pi)
                    elif hyp.startswith("π' = Versch"):
                        t = pi2 == unten(pi)
                    else:
                        emb = oben(pi) if "oben" in hyp else unten(pi)
                        cand = komp(inv(emb), pi2) if hyp.endswith("∘τ, τ fest") else komp(pi2, inv(emb))
                        if tau is None:
                            tau = cand
                        t = cand == tau
                    treffer += t
                erg.setdefault(hyp, []).append((N, treffer, len(paare)))
        return erg

    for gespiegelt in (False, True):
        for modus, titel in (("null", "führende Null (gleiche Gestalt in H_{n+1})"),
                             ("wert", "Umcodierung (gleicher Wert in H_{n+1})")):
            out(f"  {'gespiegelt' if gespiegelt else 'Original'}, {titel}: Anteil der r, für die die Hypothese gilt")
            erg = teste(gespiegelt, modus)
            for hyp, lst in erg.items():
                s = ", ".join(f"N={N}: {t}/{g}" for N, t, g in lst)
                alle = all(t == g for _, t, g in lst)
                out(f"    {hyp:30s} {'GILT' if alle else 'nein'}  ({s})")
    out()
    # Beispiele
    out("  Beispiele (N=3 -> 4):")
    for r in range(6):
        c = fak.enc(r, 2)
        pi, _ = mr_unrank(3, r)
        r0 = fak.val(3, c + [0])
        pn, _ = mr_unrank(4, r0)
        pw, _ = mr_unrank(4, r)
        out(f"    r={r} c={fmt_c(norm(c)):6s} π={pi}  führende Null: r'={r0:2d} π'={pn}  Umcodierung: π''={pw}")
    out()
    out("  Original, führende Null, Transpositionen: H_n: (n-d, c_d), H_{n+1}: (n+1-d, c_d) und zusätzlich (1, 0)")
    out("  für d = n. Nur der erste Index verschiebt sich, deshalb keine Konjugation, die beides erklärt.")
    out("  Gespiegelt: (n-d, n-d-c_d) wird (n+1-d, n+1-d-c_d) = beide Indizes +1, letzter Schritt trivial:")
    out("  π' = Verschiebung von π mit Fixpunkt 0 (bewiesen, oben exhaustiv bestätigt).")
    out("  Umcodierung (gleicher Wert r in S_{N+1}): alle Reste ändern sich (r mod (N+1) statt r mod N);")
    out("  in beiden Varianten trifft keine der sechs Hypothesen zu, auch nicht mit festem τ.")


# ===========================================================================
# D. q-Basen
# ===========================================================================

def qint(k, q):
    return k if q == 1 else (q ** k - 1) // (q - 1)


def qfak(k, q):
    p = 1
    for i in range(1, k + 1):
        p *= qint(i, q)
    return p


def qbin(a, k, q):
    if k < 0 or k > a:
        return 0
    return qfak(a, q) // (qfak(k, q) * qfak(a - k, q))


def lam_formel(alpha, q, d, e, k):
    return alpha ** k * q ** ((d - k) * (e - k)) * qbin(d, k, q) * qbin(e, k, q) * qfak(k, q)


class Koerper:
    def __init__(self, q):
        self.q = q
        if q in (2, 3):
            self.add = [[(a + b) % q for b in range(q)] for a in range(q)]
            self.mul = [[(a * b) % q for b in range(q)] for a in range(q)]
        elif q == 4:   # F_4 = {0, 1, w, w+1}, als Bits, w^2 = w+1
            self.add = [[a ^ b for b in range(4)] for a in range(4)]

            def m(a, b):
                r = 0
                for i in range(2):
                    if (b >> i) & 1:
                        r ^= a << i
                if r & 4:
                    r ^= 0b111
                return r
            self.mul = [[m(a, b) for b in range(4)] for a in range(4)]
        else:
            raise ValueError


def span(K: Koerper, vecs, m):
    s = {tuple([0] * m)}
    for v in vecs:
        neu = set()
        for w in s:
            for a in range(K.q):
                neu.add(tuple(K.add[w[i]][K.mul[a][v[i]]] for i in range(m)))
        s = neu
    return frozenset(s)


def zaehle_inj(K: Koerper, m, d):
    """Anzahl linear unabhängiger d-Tupel in F_q^m."""
    alle = list(product(range(K.q), repeat=m))

    def rec(vecs, sp):
        if len(vecs) == d:
            return 1
        tot = 0
        for v in alle:
            if v not in sp:
                tot += rec(vecs + [v], span(K, vecs + [v], m))
        return tot
    return rec([], frozenset({tuple([0] * m)}))


def zaehle_fahnen(K: Koerper, m, d):
    """Anzahl Fahnen V_1 ⊂ ... ⊂ V_d (dim V_i = i) in F_q^m."""
    alle = list(product(range(K.q), repeat=m))
    null = frozenset({tuple([0] * m)})
    ebene = {null: 1}
    for _ in range(d):
        neu = {}
        for V, anz in ebene.items():
            erw = set()
            for v in alle:
                if v not in V:
                    erw.add(span(K, list(V) + [v], m) if len(V) <= 1 else _erw(K, V, v, m))
            for U in erw:
                neu[U] = neu.get(U, 0) + anz
        ebene = neu
    return sum(ebene.values())


def _erw(K, V, v, m):
    s = set()
    for w in V:
        for a in range(K.q):
            s.add(tuple(K.add[w[i]][K.mul[a][v[i]]] for i in range(m)))
    return frozenset(s)


def loese_lambda(b, d, e, n_lo, n_hi):
    """Löst W_n(d)W_n(e) = sum_{k=0}^{d+e} λ_k W_n(d+e-k) exakt auf n = n_lo..n_hi."""
    D = d + e

    def W(n, t):
        p = 1
        for j in range(n - t + 1, n + 1):
            p *= b[j]
        return p
    pts = list(range(n_lo, n_lo + D + 1))
    A = [[Fraction(W(n, D - k)) for k in range(D + 1)] + [Fraction(W(n, d) * W(n, e))] for n in pts]
    # Gauß
    m = len(A)
    r = 0
    piv = []
    for c in range(D + 1):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        f = A[r][c]
        A[r] = [x / f for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                g = A[i][c]
                A[i] = [x - g * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    if len(piv) < D + 1:
        return None, "nicht eindeutig"
    lam = [A[i][D + 1] for i in range(D + 1)]
    ok = all(sum(lam[k] * W(n, D - k) for k in range(D + 1)) == W(n, d) * W(n, e)
             for n in range(n_lo, n_hi + 1))
    # kleinstes n, ab dem die Identität gilt (W_n(d+e) braucht n >= d+e)
    ab = None
    for n in range(D, n_hi + 1):
        if all(sum(lam[k] * W(nn, D - k) for k in range(D + 1)) == W(nn, d) * W(nn, e)
               for nn in range(n, n_hi + 1)):
            ab = n
            break
    return lam, ("ok" if ok else "verletzt") + f", gilt ab n={ab}"


def block_D():
    kopf("D. q-Basen")
    q_fam = [
        ("[j+1]_2", 2, "qfak", lambda j: qint(j + 1, 2)),
        ("[j+1]_3", 3, "qfak", lambda j: qint(j + 1, 3)),
        ("3^j - 1", 3, "qm1", lambda j: 3 ** j - 1),
        ("4^j - 1", 4, "qm1", lambda j: 4 ** j - 1),
    ]
    out("D1. Horizontgröße")
    for name, q, typ, f in q_fam:
        F = Folge(name, f, 20)
        if typ == "qfak":
            ok = all(F.Bn(n) == qfak(n + 1, q) for n in range(15))
            out(f"  {name}: B_n = [n+1]_q!  {'stimmt' if ok else 'FALSCH'} (n <= 14)")
        else:
            ok = all(F.Bn(n) == math.prod(q ** j - 1 for j in range(1, n + 1)) for n in range(15))
            gl = all(F.Bn(n) * q ** (n * (n - 1) // 2) == math.prod(q ** n - q ** i for i in range(n))
                     for n in range(15))
            out(f"  {name}: B_n = Π(q^j - 1) {'stimmt' if ok else 'FALSCH'}; "
                f"q^C(n,2)·B_n = |GL_n(F_q)| {'stimmt' if gl else 'FALSCH'} (n <= 14)")
    out()
    out("D2. Gewichte als Zählungen über F_q (Inj(d,m) = linear unabhängige d-Tupel in F_q^m,")
    out("    Fahnen(d,m) = Ketten V_1 ⊂ ... ⊂ V_d, dim V_i = i). Exhaustiv gezählt:")
    t0 = time.time()
    bereiche = {2: 4, 3: 3, 4: 3}
    for name, q, typ, f in q_fam:
        F = Folge(name, f, 20)
        K = Koerper(q)
        zeilen = []
        alles_ok = True
        mmax = bereiche[q]
        for m in range(1, mmax + 1):
            for d in range(0, min(m, 3) + 1):
                inj = zaehle_inj(K, m, d)
                fa = zaehle_fahnen(K, m, d)
                borel = q ** (d * (d - 1) // 2) * (q - 1) ** d
                if typ == "qfak":
                    n = m - 1
                    if n < d:
                        continue
                    W = F.W(n, d)
                    ok = (fa == W) and (inj == borel * W)
                    zeilen.append(f"m={m},d={d}: Inj={inj}, Fahnen={fa}, W_{n}({d})={W}")
                else:
                    n = m
                    W = F.W(n, d)
                    ok = (inj == q ** (d * (d - 1) // 2) * W) and (W == (q - 1) ** d * fa)
                    zeilen.append(f"m={m},d={d}: Inj={inj}, Fahnen={fa}, W_{n}({d})={W}")
                alles_ok &= ok
        if typ == "qfak":
            out(f"  {name}: W_n(d) = #Fahnen(d, n+1) und |Inj(F_q^d, F_q^{{n+1}})| = q^C(d,2)·(q-1)^d·W_n(d): "
                f"{'stimmt' if alles_ok else 'FALSCH'} (m = n+1 <= {mmax}, d <= 3)")
        else:
            out(f"  {name}: |Inj(F_q^d, F_q^n)| = q^C(d,2)·W_n(d) und W_n(d) = (q-1)^d·#Fahnen(d, n): "
                f"{'stimmt' if alles_ok else 'FALSCH'} (m = n <= {mmax}, d <= 3)")
        out("     " + "; ".join(zeilen))
    # Formelprüfung für große n (ohne Aufzählung)
    ok = True
    for q in (2, 3, 4, 5):
        for N in range(0, 12):
            for d in range(0, N + 1):
                inj = math.prod(q ** N - q ** i for i in range(d))
                Wqf = math.prod(qint(j, q) for j in range(N - d + 1, N + 1))   # [N]...[N-d+1]
                Wm1 = math.prod(q ** j - 1 for j in range(N - d + 1, N + 1))
                ok &= inj == q ** (d * (d - 1) // 2) * (q - 1) ** d * Wqf
                ok &= inj == q ** (d * (d - 1) // 2) * Wm1
    out(f"  Formelvergleich q = 2..5, Dimension <= 11: {'stimmt' if ok else 'FALSCH'}")
    out(f"  (Aufzählung {time.time() - t0:.1f} s)")
    out()

    out("D3. Strukturkonstanten W_n(d)W_n(e) = Σ_k λ_k W_n(d+e-k), exakt gelöst, d <= e <= 4,")
    out("    Prüfung auf n bis d+e+25; Vergleich mit λ_k = α^k q^{(d-k)(e-k)} [d k]_q [e k]_q [k]_q!")
    faelle = []
    for name, q, typ, f in q_fam:
        alpha = 1 if typ == "qfak" else q - 1
        faelle.append((name, alpha, q, [0] + [f(j) for j in range(1, 50)]))
    # allgemeine affine Rekursion b_n = α + q b_{n-1} (n >= 2)
    for alpha in (0, 1, 2, 3):
        for q in (1, 2, 3):
            if alpha == 0 and q == 1:
                continue
            for b1 in (2, 3, 5):
                b = [0, b1]
                for _ in range(48):
                    b.append(alpha + q * b[-1])
                faelle.append((f"α={alpha},q={q},b1={b1}", alpha, q, b))
    # negative α
    for alpha, q, b1 in ((-1, 2, 3), (-1, 3, 2), (-2, 3, 2)):
        b = [0, b1]
        for _ in range(48):
            b.append(alpha + q * b[-1])
        faelle.append((f"α={alpha},q={q},b1={b1} ({','.join(map(str, b[1:6]))},...)", alpha, q, b))
    # b_1 außerhalb der Rekursion
    for b1 in (7, 2):
        b = [0, b1, 3]
        for _ in range(48):
            b.append(1 + b[-1])
        faelle.append((f"b1={b1}, b_j=j+1 ab j=2 (Rekursion erst ab n=3)", 1, 1, b))
    gesamt_ok = True
    for name, alpha, q, b in faelle:
        abweichung = []
        ab_max = 0
        nichtneg = True
        for d in range(1, 5):
            for e in range(d, 5):
                lam, status = loese_lambda(b, d, e, d + e + 2, d + e + 25)
                if lam is None:
                    abweichung.append((d, e, status))
                    continue
                soll = [Fraction(lam_formel(alpha, q, d, e, k)) for k in range(d + e + 1)]
                if lam != soll or not status.startswith("ok"):
                    abweichung.append((d, e, [str(x) for x in lam], status))
                if any(x < 0 for x in lam):
                    nichtneg = False
                ab = int(status.split("ab n=")[1]) if "ab n=" in status and status.split("ab n=")[1] != "None" else None
                ab_max = max(ab_max, (ab - (d + e)) if ab is not None else 99)
        gesamt_ok &= not abweichung
        out(f"  {name:55s}: {'Formel stimmt' if not abweichung else 'ABWEICHUNG ' + str(abweichung[:2])}"
            f", λ {'>= 0' if nichtneg else 'mit Vorzeichen'}, gilt ab n = d+e+{ab_max} (max über d,e)")
    out(f"  Gesamt: {'alle Fälle stimmen mit der Formel' if gesamt_ok else 'Abweichungen, siehe oben'}")
    out()
    out("  Beispiele (λ_0, λ_1, ...):")
    for (name, alpha, q, b) in faelle[:4]:
        for d, e in ((1, 1), (1, 2), (2, 2)):
            lam = [lam_formel(alpha, q, d, e, k) for k in range(min(d, e) + 1)]
            out(f"    {name:8s} d={d}, e={e}: {lam}")
    out("  Vermutete Form ohne α-Faktor q^{(d-k)(e-k)}[d k][e k][k]! = Fall α = 1: richtig für [j+1]_q,")
    out("  für q^j - 1 (α = q-1) kommt (q-1)^k hinzu.")
    out()
    out("  Beweis (Induktion über e): b_{n-e} = q^{m-e} b_{n-m} + α[m-e]_q für m >= e (Rekursion m-e mal),")
    out("  also W(m)·b_{n-e} = q^{m-e} W(m+1) + α[m-e]_q W(m). Mit m = d+e-k folgt")
    out("  λ^{(d,e+1)}_k = q^{d-k} λ^{(d,e)}_k + α[d-k+1]_q λ^{(d,e)}_{k-1}, und die Formel erfüllt diese")
    out("  Rekursion wegen [e+1 k]_q = [e k]_q + q^{e-k+1}[e k-1]_q und [d k]_q[k]_q! = [d-k+1]_q[d k-1]_q[k-1]_q!.")
    # numerische Prüfung der Rekursion
    ok = True
    for alpha in (0, 1, 2, 3, -1):
        for q in (1, 2, 3, 4):
            for d in range(0, 6):
                for e in range(0, 6):
                    for k in range(0, d + e + 2):
                        links = lam_formel(alpha, q, d, e + 1, k) if k <= min(d, e + 1) else 0
                        r1 = q ** max(d - k, 0) * (lam_formel(alpha, q, d, e, k) if k <= min(d, e) else 0)
                        r2 = (alpha * qint(d - k + 1, q) * lam_formel(alpha, q, d, e, k - 1)
                              if 1 <= k <= min(d, e) + 1 else 0)
                        if k <= d and links != r1 + r2:
                            ok = False
    out(f"  Rekursion der Formel numerisch (α in {{-1,0,1,2,3}}, q <= 4, d,e <= 5): {'stimmt' if ok else 'FALSCH'}")


def main():
    t0 = time.time()
    out("experiments_einbettung.py — Ordinalzahlen, Goodstein, Myrvold–Ruskey, q-Basen (03.12.2026)")
    for blk in (block_A, block_B, block_C, block_D):
        t1 = time.time()
        blk()
        out(f"[{blk.__name__}: {time.time() - t1:.1f} s]")
    out()
    out(f"Laufzeit gesamt: {time.time() - t0:.1f} s")
    os.makedirs(os.path.dirname(AUSGABE), exist_ok=True)
    with open(AUSGABE, "w", encoding="utf-8") as fh:
        fh.write("\n".join(ZEILEN) + "\n")


if __name__ == "__main__":
    main()
