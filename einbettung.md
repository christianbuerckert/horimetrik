# Einbettung der Horimetrik in bekannte Mathematik

Arbeitsdokument vom 03.12.2026. Die Frage war, wo die Horimetrik in
der vorhandenen Mathematik ankommt.

**Belege:**
- Literaturprüfung am 03.12.2026; die Quellen stehen am Ende
- Rechnerexperimente: `programme/experiments_einbettung.py`, Ausgabe
  in `daten/einbettung/ergebnisse.txt`
- Lean: `lean/Horimetrik/Ordnung.lean`
- Review aller Aussagen durch Fable am 03.12.2026; die Befunde sind
  eingearbeitet

## Kurzfassung

| Gebiet | Was die Horimetrik dort ist | Status |
|---|---|---|
| Ordinalzahlen | Horizonte sind Normkugeln in $\omega^\omega$; der Wert ist der Rang in der Kugel, die Gestalt die Ordinalzahl | Kern in Lean, Rest auf Papier |
| Goodstein-Folgen | Die führende Null ist der Basiswechsel einer schwachen Goodstein-Folge mit gemischter Basis | Termination, Längenrekursion und Ackermann-Wachstum in Lean |
| Burnside-Ring von $S_\infty$ (Harman–Snowden) | Gestalt-Halbring und Auswertung: Gestalten sind Mengen von Injektionen, der Wert ist das Maß $\mu_{n+1}$ | Übersetzung; die Horizonte haben dort kein Gegenstück |
| q-Kombinatorik | Affine Rekursion heißt, die Gewichte sind q-fallende Fakultäten; die Produktformel ist explizit | bewiesen und gerechnet; vermutlich Elliott 2014 in anderer Normierung |
| Informatik | Das Fakultätssystem ist das Rangsystem des Myrvold–Ruskey-Algorithmus; die Ziffern sind die Fisher–Yates-Wahlen | exhaustiv geprüft, an der Quelle bestätigt |

Am tragfähigsten ist E2 auf dem Fundament von E1. Diese Einbettung ist
durchgehend belegt und benutzt genau das Eigene der Horimetrik, nämlich
Horizont und führende Null. Sie trifft außerdem eine Frage, die
Fernández-Duque und Weiermann ausdrücklich nennen.

Bezeichnungen wie in `basen.md`:
- Basisfolge $b_j\ge2$, Horizont $H_n^b$
- Gestalt $c$ mit $c_d=a_{n-d}$
- Gewicht $W_n(d)=b_n\cdots b_{n-d+1}$, Wert $V_n=\sum_d c_d W_n(d)$
- Fakultätssystem: $b_j=j+1$, $W_n(d)=(n+1)^{\underline d}$,
  Darstellbarkeit $\sigma(c)=\max(d+c_d)\le n$

## E1. Horizonte sind Normkugeln in $\omega^\omega$ (S49)

Jeder Gestalt entspricht die Ordinalzahl
$\alpha(c)=\sum_d\omega^d c_d$ in Cantor-Normalform. Die
**Gestaltordnung** vergleicht am höchsten Index, an dem sich zwei
Gestalten unterscheiden. Im Fakultätssystem ist $\sigma$ eine Norm im
schwachen Sinn: Für jedes $n$ gibt es nur endlich viele Ordinalzahlen
mit $\sigma\le n$. Die Normkugel $\{\sigma\le n\}$ ist der Horizont
$H_n$.

**Satz S49.** Für jede Basisfolge gilt:
1. In jedem Horizont stimmt die Wertordnung mit der Gestaltordnung
   überein.
2. Der Wert ist die Zählfunktion:
   $V_n(c)=\#\{c'\in H_n: c'<_\omega c\}$.
3. Die Gestaltordnung ist eine Wohlordnung vom Typ $\omega^\omega$.

Ist $b$ monoton wachsend, gilt außerdem:

4. Die Horizonte sind geschachtelt, und $Z$ ist die Inklusion.
5. Für $c\in H_n$, $c'\in H_m$, $n\le m$ und $c<_\omega c'$ ist
   $V_n(c)<V_m(c')$.

Teil 5 lässt sich nicht umkehren. $(2;X)$ hat den Wert 3 und $(4;4)$ den
Wert 4, aber $4<_\omega X$. Auch die Voraussetzung $n\le m$ ist nötig:
$(3;3)$ und $(2;X)$ haben beide den Wert 3.

**Beweis.**
- Teil 1 und 2: Die Wertordnung eines Stellenwertsystems ist
  lexikographisch von vorn, und die vorderste Ziffer ist der höchste
  Gestaltindex. Dazu kommt die Bijektion $V_n:H_n\to[0,B_n)$.
- Teil 3: Die Ordnung ist Colex auf $\mathbb N\to_0\mathbb N$.
- Teil 4 und 5: Bei monotonem $b$ fällt $W_n(d)$ in $n$ nicht.

∎

**In Lean** (`Ordnung.lean`):

| Teil | Sätze |
|---|---|
| 1 | `evb_lt_evb_iff` |
| 2 | `ncard_shapeLt`, `equivLt` |
| 3, nur Wohlordnung und Einbettung unter $\omega^\omega$ | `shapeLt_iff_colex`, `shapeLt_wellFounded`, `toOrd_lt_toOrd_iff`, `toOrd_lt_omega0_opow_omega0` |
| 4 | `Representable.succ` |
| Existenz der Darstellung | `exists_evb_eq`, `card_representable` |

Dass der Typ genau $\omega^\omega$ ist, ist Standard und nicht
formalisiert. Teil 5 ist ein Papierbeweis.

Dass der Wert der Rang ist, gilt in jedem Stellenwertsystem und ist für
sich nicht neu. Neu ist die Lesart mit der Norm $\sigma$, die die
Horizonte zu Normkugeln macht.

**Lesart.** Die Horimetrik betrachtet dieselbe Folge endlicher
Ordnungen auf zwei Arten:
- **Inklusion ($Z$):** Die Ordinalzahl bleibt fest, und der Limes ist $\omega^\omega$.
- **Rang ($L$):** Der Rang bleibt fest, und der Limes ist $\omega$.

Wert und Gestalt sind Rang und Ordinalzahl. Für $\sigma(\alpha)\le n$
sagt der Auswertungssatz S2 dann:
$\#\{\beta<\alpha:\sigma(\beta)\le n\}$ ist die Substitution
$\omega^d\mapsto(n+1)^{\underline d}$. Außerhalb der Kugel gilt das
nicht: Für $\alpha=\omega\cdot5$ und $n=2$ zählt man 6, die Substitution
ergibt 15.

Zum Vergleich, als eigene Rechnung: Für die Norm $\max(d+1,c_d+1)$ ist
die Kugel die Menge der $n$-stelligen Zahlen zur Basis $n$, und die
Zählfunktion ist die Substitution $\omega\mapsto n$. Ob die Literatur die
*slow-growing*-Hierarchie so als Zählfunktion führt, haben wir nicht
geprüft. Buchholz–Cichon–Weiermann (1994) benutzen nur die Endlichkeit
der Normkugeln. Die Norm $\sigma$ ist vom Max-Typ und erfüllt ihre
additiven Axiome nicht.

**Gestalt-Halbring und Hessenberg.**
- Die Gestaltaddition ist die natürliche Summe.
- Beim Produkt verbindet die Schar $X(X-h)\cdots(X-(d-1)h)$ beide
  Welten: Für $h=0$ ist es das natürliche Produkt (Hessenberg), für
  $h=1$ das Gestaltprodukt. Nach dem Grad filtriert hat der
  Gestalt-Halbring den Hessenberg-Halbring als zugehörigen graduierten
  Halbring.
- Der Hessenberg-Halbring liegt sogar im Gestalt-Halbring:
  $X^d=\sum_k S(d,k)\,X^{\underline k}$ hat nichtnegative
  Stirling-Koeffizienten. Echt kleiner ist er, weil
  $X^{\underline 2}=X^2-X$ in der Monombasis ein negatives Vorzeichen hat.
- Das Gestaltprodukt ist das einzige Produkt auf Gestalten, unter dem
  alle $V_n$ multiplikativ sind, solange das Ergebnis im Horizont liegt
  (`ev_injective`).

**Die Seitentreue in dieser Sprache:** Nimmt man eine Operation aus der
Rangwelt (ℕ) und die andere aus der Ordinalwelt (natürliche Summe bzw.
Gestaltprodukt), dann ist das Paar bei freiem Horizont nie distributiv.

**Allgemeine Basen.** Für monotones $b$ ist der Limes unter Inklusion
$\omega^\omega$, wenn $b$ unbeschränkt ist. Ist $b$ beschränkt, besteht
der Limes aus den Gestalten mit $c_d<\sup b$ und hat den Typ $\omega$.
Die **Spaltung** aus `basen.md` heißt: Ein Horizont ist kein
Anfangsstück des nächsten.

## E2. Goodstein-Folgen mit gemischter Basis (S50)

Ein Hori-Goodstein-Schritt geht so: Gestalt festhalten, Horizont um
eins erhöhen (die führende Null $Z$), dann vom Wert eins abziehen. Das
ist der Basiswechsel der klassischen *schwachen* Goodstein-Folge, nur
mit fallenden Fakultäten statt Potenzen als Gewichten. Fernández-Duque
und Weiermann schreiben in „A walk with Goodstein“ (2024, Fußnote 1),
Goodstein-Prozesse mit gemischten Basen („mixed bases“) könnten von
Interesse sein. Dass damit Stellenwertsysteme wie dieses gemeint sind,
ist unsere Deutung. Nach unserer Recherche hat solche Folgen bisher
niemand untersucht. Gelesen haben wir allerdings nicht die Arbeit von
Meskens und Weiermann (2015) über Goodstein-Folgen mit „slowly changing
bases“, die dort zitiert wird.

**Satz S50 (Termination).** Für jede monoton wachsende Basisfolge
erreicht jede Hori-Goodstein-Folge die Gestalt 0. In Lean sind das
`goodstein` und `goodstein_fak`, der Schritt heißt `goodsteinStep`.
Grund: Nach S49 ist „eins abziehen“ im neuen Horizont ein Schritt abwärts
in der Gestaltordnung.

**Längen.** Jeder Schritt erhöht den Horizont um 1, die Länge ist also
Endhorizont minus Starthorizont. $F_d(n)$ sei der Endhorizont ab
$(n;X^d)$. Dann gilt

$$F_0(n)=n+1,\qquad F_d(n)=F_{d-1}^{\,b_{n+2-d}}(n),$$

und ab $(n;c)$ ist der Endhorizont
$F_D^{c_D}\circ\cdots\circ F_1^{c_1}(n+c_0)$.

**Beweis.** Im Horizont $n+1$ setzt das Borgen an Stelle $d$ die
Ziffern darunter auf ihre Maxima $c_e=b_{n+1-e}-1$ für $e<d$. Abarbeiten
liefert $F_0^{\,b_{n+1}-1}(n+1)=F_1(n)$ und danach
$F_e^{\,b_{n+1-e}-1}(F_e(n))=F_e^{\,b_{n+1-e}}(n)$. ∎

Die Rekursion ist gegen die schrittweise Simulation geprüft, mit mehr
als 1000 Startpaaren in sechs Familien. Klassisch schwach mit Basis $k$
gilt $G_d(k)=G_{d-1}^{\,k+1}(k)$.

| Basisfolge | $F_1^c(n)$ | $F_2(n)$ |
|---|---|---|
| Fakultät $j+1$ | $2^c(n+2)-2$ | $(n+2)2^{n+1}-2$ |
| klassisch (Basis $k$) | $2^c(k+1)-1$ | $(k+1)2^{k+1}-1$ |
| $2j$ | $3^c(n+1)-1$ | $(n+1)9^n-1$ |
| $2^j$ | $F_1(n)=n+2^{n+1}$ | Turm der Höhe etwa $2^n$ |

**In Lean** (`GoodsteinLaenge.lean`, `GoodsteinWachstum.lean`,
`GoodsteinSchranke.lean`, `GoodsteinSatz.lean`):
- Die Rekursion ist bewiesen: Die Folge ab der Einheitsgestalt vom
  Grad $d$ im Horizont $n$ erreicht die 0 im Horizont $F_d(n)$
  (`goodsteinLength_unit`), für jede monotone Basisfolge. Für
  beliebige Gestalten gilt die Verkettungsformel
  (`goodsteinLength_eq_iterGF`).
- Der Schritt selbst hat eine explizite Formel (`goodsteinStep_c`):
  Die niedrigste besetzte Stelle sinkt um eins, alle Stellen darunter
  springen auf ihr Maximum.
- $F_1(n)=2n+2$ und $F_2(n)=(n+2)2^{n+1}-2$ im Fakultätssystem
  (`gF_fak_one`, `gF_fak_two`).

**Satz S53 (Ackermann-Wachstum, Lean).** Mit der
Ackermann-Péter-Funktion $A$ gilt im Fakultätssystem

$$A(d,k)+d\;\le\;F_d(k+d)\;<\;A(3d+1,\,k+d).$$

- Die untere Schranke gilt für jede Basisfolge mit $b_j\ge j+1$
  (`ack_add_le_gF`), die obere im Fakultätssystem
  (`gF_fak_lt_ack_three`).
- Jedes einzelne $F_d$ ist primitiv-rekursiv (`nat_primrec_gF_fak`).
- Entlang der Diagonale nicht: Zu jeder primitiv-rekursiven Funktion
  $f$ gibt es ein $N$, sodass für alle $n\ge N$ die Folge ab
  $(2n+2)^{\underline n}$ im Horizont $2n+1$ mehr als $f(n)$ Schritte
  braucht (`exists_lt_goodsteinLength`,
  `not_nat_primrec_goodsteinLength`).

Daraus folgt mit dem Satz von Parsons (die in $I\Sigma_1$ beweisbar
totalen Funktionen sind genau die primitiv-rekursiven), dass
$I\Sigma_1$ nicht beweist, dass alle Hori-Goodstein-Folgen des
Fakultätssystems enden. Das Enden jeder einzelnen Folge ist dagegen
beweisbar. Dieser letzte Schritt ist das
Standardargument wie bei den klassischen schwachen Folgen und nicht
formalisiert.

**Befunde:**
- **Gleiche Stufe wie klassisch.** Mit $h=n+2$ bzw. $h=k+1$ gelten
  $\tilde F_d(h)=\tilde F_{d-1}^{\,h+1-d}(h)$ und
  $\tilde G_d(h)=\tilde G_{d-1}^{\,h}(h)$. Das sind Hardy-Funktionen zu
  $\omega^d$ mit den Fundamentalfolgen $\omega^d[h]=\omega^{d-1}(h+1-d)$
  (Fakultät) bzw. $\omega^{d-1}h$ (klassisch). Bei Grad 1 sind beide
  gleich, bei Grad 2 unterscheiden sie sich genau um den Faktor 2.
- **Stufensprung.** Die Stufe von $F_d$ hängt vom Wachstum der Basen
  ab, weil die Iterationszahl $b_{n+2-d}$ ist. Lineare Basen geben Stufe
  $f_d$, exponentielle ($2^j$, $2^{j+1}-1$) Stufe $f_{d+1}$. Wo genau
  die Schwelle liegt, ist offen; polynomiale Basen bleiben vermutlich auf
  Stufe $d$.
- **$j+2$** ist das um einen Index verschobene Fakultätssystem. Alle
  Längen stimmen nach Verschiebung des Horizonts überein.
- **Zahlenfolgen** stehen in `daten/einbettung/ergebnisse.txt`. Im
  Fakultätssystem lauten die Längen ab dem kleinsten Horizont für
  $m=0,1,\ldots$: 0, 1, 2, 4, 6, 8, 9, 11, 15, 19, 23, 27, 75, 187, …

**V16, großteils beantwortet:** Die Länge ist die Hardy-Funktion zu
$\lambda[h]=\beta+\omega^{d-1}(h+1-d)$. Mit dem normbasierten Vorgänger
$\max\{\beta<\alpha:\sigma(\beta)\le n+1\}$ gilt das per Definition. Offen
ist nur, ob das in das Schema von Buchholz–Cichon–Weiermann (Schranke
$N\alpha+n$) bzw. von Fernández-Duque–Weiermann (Theorem 7.12) passt.

## E3. Gestalt-Halbring und Burnside-Ring von $S_\infty$ (S51)

Harman und Snowden („Oligomorphic groups and tensor categories“,
arXiv:2204.04526) betrachten die Menge $\Omega^{[d]}$ der $d$-Tupel
verschiedener Elemente einer abzählbaren Menge $\Omega$ unter der
unendlichen symmetrischen Gruppe $S$. Es gilt
$\Omega^{[d]}=S/S(d)$ mit dem Fixator $S(d)$ von $d$ Punkten. Diese
transitive Menge ist das Gegenstück zum freien FI-Modul $M(d)$. Die
Maße sind $\mu_t(\Omega^{[d]})=t^{\underline d}$. Ihr Theorem 14.4
sagt: Der Ring $\Theta(S)$, der das universelle Maß trägt, ist der Ring
der ganzwertigen Polynome, mit $[\Omega^{(n)}]\mapsto\binom xn$. Der
Burnside-Ring aus Abschnitt 3.5 ist größer.

**Übersetzung** (eigene Rechnung):
- Gestalt $\sum c_dX^{\underline d}$ ↔ Menge
  $\bigsqcup_d c_d\,\Omega^{[d]}$. Der Gestalt-Halbring liegt so im
  Halbring der Isomorphieklassen.
- Gestaltprodukt ↔ kartesisches Produkt. Die Bahnzerlegung
  $\Omega^{[d]}\times\Omega^{[e]}=\bigsqcup_k\binom dk\binom ek k!\,\Omega^{[d+e-k]}$
  ist genau die Produktformel S3.
- Wert ↔ Maß: $V_n=\mu_{n+1}$. Elementar ist das die FI-Menge
  $\bigsqcup c_d\,\mathrm{Inj}([d],-)$, ausgewertet an $[n+1]$.
- Führende Null ↔ Wechsel von $\mu_t$ zu $\mu_{t+1}$.

**Grenze der Einbettung.** Sie erfasst den Gestalt-Halbring und die
Auswertung, aber nicht die Horizonte. Übertragen würde die Seitentreue
sagen: Bei freiem Maßparameter $t$ gibt es keine distributive
Arithmetik, die zugleich der Mengenstruktur und den Maßwerten folgt.
Bewiesen ist sie aber nur für den Hori-Raum mit seinen Ziffernschranken
$c_d\le n-d$. Der Lean-Beweis braucht sie, weil $a\oplus a$ nicht in
$H_2$ passt. Im Burnside-Bild haben diese Schranken kein natürliches
Gegenstück.

Das Umfeld ist aktiv: Darstellungsstabilität und FI-Moduln
(Church–Ellenberg–Farb), oligomorphe Gruppen und interpolierte
Kategorien (Harman–Snowden, Deligne).

## E4. Affine Rekursion = q-fallende Fakultäten (S52)

Aus $b_n=\alpha+q\,b_{n-1}$ folgt $b_{n-i}=(b_n-\alpha[i]_q)/q^i$,
denn $[i]_q+q^i=[i+1]_q$. Mit $x=b_n$ ist

$$W_n(d)=q^{-\binom d2}\prod_{i<d}\bigl(x-\alpha[i]_q\bigr),$$

eine verschobene und skalierte q-fallende Fakultät.

**Satz S52 (Produktformel).** Für $b_n=\alpha+q\,b_{n-1}$ gilt

$$W_n(d)\,W_n(e)=\sum_k\alpha^k\,q^{(d-k)(e-k)}\binom dk_{\!q}\binom ek_{\!q}[k]_q!\;W_n(d+e-k).$$

Bewiesen ist sie per Induktion über $e$ mit der q-Pascal-Regel,
gerechnet in 42 Fällen ($d\le e\le4$), symbolisch nachgeprüft für
$d\le3$, $e\le4$. Wo sie gilt, hängt von $b_1$ ab: Gilt die Rekursion
ab $n=2$, dann gilt die Formel ab $n=d+e$. Gilt die Rekursion erst ab
$n=3$ ($b_1$ frei, wie in `basen.md`), dann gilt sie ab $n=d+e+1$.

| Fall | Was herauskommt |
|---|---|
| $q=1$, $\alpha=1$ | S3 (Fakultätssystem) |
| $\alpha=0$ | nur $\lambda_0=q^{de}$ (z. B. $2^j$) |
| $\alpha<0$ | die Formel gilt weiter, aber mit Vorzeichen |

**Umkehrung, elementar, für gradtreue Produkte.** Ist $X\cdot X$ eine
Kombination von Gewichten vom Grad höchstens 2, dann gibt
$b_n^2=\lambda_2b_nb_{n-1}+\lambda_1b_n+\lambda_0$ die Teilbarkeit
$b_n\mid\lambda_0$ für alle $n$. Bei unbeschränktem $b$ ist also $\lambda_0=0$ und
$b_n=\lambda_2b_{n-1}+\lambda_1$. Bei unbeschränktem $b$ gibt es ein gradtreues Gestaltprodukt mit
Koeffizienten in ℕ deshalb genau bei affiner Rekursion mit
$\alpha\ge0$, $q\ge1$. Ohne die Gradbedingung reicht $X\cdot X$ allein
nicht: Für $b_n=b_{n-1}b_{n-2}$ ist $b_n^2=W_n(3)$. Dieser Fall ist
offen.
Das ist ein Papierbeweis, nicht formalisiert.

**Literatur.** S52 dürfte Elliotts Theorem 1.5/1.6 (INTEGERS 14, 2014)
in anderer Normierung sein. Im Detail abgeglichen haben wir das nicht.
Als Charakterisierung über Ganzzahligkeit haben wir die Umkehrung nicht
gefunden.

**Kombinatorik im kanonischen Fall** $b_j=[j+1]_q$, nachgezählt über
$\mathbb F_q$:
- $W_n(d)$ ist die Anzahl der partiellen Fahnen
  $V_1\subset\cdots\subset V_d$ in $\mathbb F_q^{n+1}$.
- Die injektiven linearen Abbildungen
  $\mathbb F_q^d\to\mathbb F_q^{n+1}$ zählen
  $q^{\binom d2}(q-1)^d\,W_n(d)$.
- $\lvert H_n\rvert=[n+1]_q!$ ist die Anzahl der vollständigen Fahnen.

Für $\alpha=1$ sind die Koeffizienten
$q^{(d-k)(e-k)}\binom dk_q\binom ek_q[k]_q!$. Normiert man auf injektive
Abbildungen, wird daraus $\binom dk_q\binom ek_q\,\lvert GL_k(\mathbb F_q)\rvert$,
das VI-Gegenstück zu den FI-Vielfachheiten. Das ist eine eigene
Rechnung; in der VI-Literatur haben wir es nicht nachgelesen.

**V18, offen:** Auf G-Mengen zerfällt das Produkt nicht in
Fahnenbahnen. Die Paare verschiedener Geraden bilden eine einzige Bahn
der Größe $q\cdot W(2)$. Die Gleichheit gilt nur für Kardinalitäten. Gilt
sie in $\Theta(GL_\infty(\mathbb F_q))$, oder mit den Bahnen
$\mathrm{Inj}(\mathbb F_q^d,-)$ statt der Fahnen?

## E5. Informatik: Ränge von Permutationen

**Myrvold–Ruskey (2001)**, Volltext geprüft: Ihr Unranking `unrank1`
tauscht $\pi[N-1]$ mit $\pi[r\bmod N]$ und rechnet mit
$\lfloor r/N\rfloor$ weiter. Die Reste in der Folge $N,N-1,\ldots$ sind
genau die Gestalt von $r$ im Horizont $N-1$. Das ist exhaustiv geprüft
für $N\le8$ und alle $r$, zusammen $\sum_{N\le8}N!=46\,233$ Fälle. Der
Rang $r$ ist also der Hori-Wert, die Ziffern sind die Wahlen des
Fisher–Yates-Shuffles. Die OEIS-Einträge A060117 und A060118 benutzen
Varianten von `unrank2`, also das klassische Fakultätssystem. Dadurch
hängt die Nummerierung dort nicht von $N$ ab.

**Die führende Null:**
- Für das Original haben wir keine einfache Beschreibung gefunden. Sechs
  naheliegende Hypothesen sind für $N\le7$ widerlegt.
- In der **gespiegelten Variante** tauscht man $\pi[N-1]$ mit
  $\pi[N-1-(r\bmod N)]$, Rest 0 heißt dann „kein Tausch“. Dort ist die
  führende Null genau „dieselben Tauschschritte in der größeren Gruppe“,
  also $\pi\mapsto1\oplus\pi$. Das passt zu V13 und ist bewiesen und für
  $N\le7$ exhaustiv geprüft.
- Mit S49 folgt: Die gespiegelten Ränge ordnen die endlichen
  Permutationen verträglich mit allen $S_N$ und mit Ordnungstyp
  $\omega^\omega$. Neue Elemente kommen dabei unten hinzu.

**Entropiecodierung, als Analogie und nicht als Anwendung:** Duda
(2014) unterscheidet ANS, das die Ziffer an der niedrigstwertigen Stelle
anfügt (Stapel), von der arithmetischen Codierung, die an der
höchstwertigen Stelle anfügt (Intervall). Townsend (2020) nennt das
LIFO gegenüber FIFO. Das entspricht in der Horimetrik der Wertseite mit
Horner-Schema und der Bruchseite mit Cantor-Reihe. Ob die Seitentreue
dort etwas aussagt, ist offen.

**Nicht gefunden:** eine Anwendung, in der es darauf ankommt, wie sich
Permutationsränge beim Übergang von $S_N$ zu $S_{N+1}$ verhalten.

## Was bekannt ist und was neu sein dürfte

**Bekannt**, die Horimetrik setzt es nur zusammen:
- gemischte Basen; dass der Wert der Rang ist (gilt in jedem
  Stellenwertsystem); das Unranking-System von Myrvold–Ruskey
- Normen und die Wohlordnung von $\omega^\omega$; schwache
  Goodstein-Folgen, ihre Hardy-Längen und ihre Unbeweisbarkeit in
  $I\Sigma_1$
- die Linearisierung fallender Fakultäten, die FI-Zerlegung, die
  Fahnenzählungen
- die Maße auf $S_\infty$-Mengen (Harman–Snowden)
- vermutlich die Produktformel S52 (Elliott)

**Vermutlich neu**, nach dem Stand der Recherche vom 03.12.2026:
- die Lesart „Wert = Rang, Gestalt = Ordinalzahl“ mit der Max-Norm
  $\sigma$, und die Seitentreue als Unverträglichkeit von Rang- und
  Ordinalarithmetik bei freiem Horizont
- Goodstein-Folgen mit gemischter Basis, mit Längenrekursion,
  Ackermann-Wachstum (S53) und Stufensprung. Vorbehalt: Meskens–Weiermann 2015 haben wir nicht
  gelesen.
- die Umkehrung „gradtreues Gestaltprodukt in ℕ ⇒ affine Rekursion“
  als Charakterisierung. Sie ist elementar.

## Quellen

Alle Quellen dieser Liste haben wir am 03.12.2026 abgerufen und an
der betreffenden Stelle nachgelesen.
- W. Buchholz, A. Cichon, A. Weiermann: A uniform approach to fundamental sequences and hierarchies. Math. Logic Quarterly 40 (1994) 273–286, https://epub.ub.uni-muenchen.de/3849/
- D. Fernández-Duque, A. Weiermann: A walk with Goodstein. Bull. Symb. Log. 30 (2024), https://arxiv.org/abs/2004.09110
- N. Harman, A. Snowden: Oligomorphic groups and tensor categories, https://arxiv.org/abs/2204.04526
- T. Church, J. Ellenberg, B. Farb: FI-modules and stability for representations of symmetric groups, https://arxiv.org/abs/1204.4533
- J. Elliott: Newton basis relations and applications to integer-valued polynomials and q-binomial coefficients. INTEGERS 14 (2014) #A38
- W. Myrvold, F. Ruskey: Ranking and unranking permutations in linear time. Inf. Process. Lett. 79 (2001) 281–284
- J. Duda: Asymmetric numeral systems, https://arxiv.org/abs/1311.2540
- J. Townsend: A tutorial on the range variant of asymmetric numeral systems, https://arxiv.org/abs/2001.09186

Nur als Zitat bei Fernández-Duque–Weiermann gesehen: F. Meskens,
A. Weiermann, Classifying phase transition thresholds for Goodstein
sequences and hydra games, in: Gentzen's Centenary, Springer 2015.
