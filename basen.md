# Horimetrik für allgemeine Basisfolgen

Arbeitsdokument, begonnen am 03.12.2026. Frage: Ist die Seitentreue ein
Satz über Fakultäten oder über Stellenwertsysteme überhaupt? Fernes
Ziel ist ein Satz der Form „Ein Stellenwertsystem trägt genau dann
zwei Rechenwelten und keine gemischte, wenn …“.

## Rahmen

Eine **Basisfolge** ist $b=(b_1,b_2,\ldots)$ mit ganzen $b_j\ge2$.
Das Fakultätssystem der Horimetrik ist $b_j=j+1$, das Dezimalsystem
$b_j=10$.

- Horizont: $H_n^b=\{(a_1,\ldots,a_n):0\le a_i<b_i\}$, mit
  $B_n=\prod_{j\le n}b_j=|H_n^b|$.
- Wert: $V_n(a)=\sum_i a_i\prod_{j=i+1}^{n}b_j$. Das ist die übliche
  gemischte Basis, also eine Bijektion $H_n^b\to[0,B_n)$.
- Gestalt: $c_d=a_{n-d}$ (Abstand vom rechten Ende). Das Gewicht des
  Koeffizienten $d$ im Horizont $n$ ist
  $W_n(d)=\prod_{j=n-d+1}^{n}b_j$, und $V_n=\sum_d c_d\,W_n(d)$.
  Im Fakultätssystem ist $W_n(d)=(n+1)^{\underline d}$.
- Darstellbar: $c$ liegt in $H_n$, wenn $c_d<b_{n-d}$ für $d<n$ und
  $c_d=0$ für $d\ge n$. Der Horiraum ist
  $\mathcal H^b=\{(n,c): c\text{ darstellbar in }H_n\}$.
- Strukturtreue Erweiterung $Z:(n,c)\mapsto(n+1,c)$ (führende Null).
  Sie ist überall definiert, wenn $b$ monoton wächst.
- **Spaltung:** $Z$ ändert den Wert genau dann, wenn sich ein Gewicht
  $W_n(d)$ mit $n$ ändert. Weil $b_1$ in keinem Gewicht vorkommt, ist
  das genau dann der Fall, wenn $(b_j)_{j\ge2}$ nicht konstant ist.
  Im Dezimalsystem und bei $2,3,3,3,\ldots$ fallen Wert und Gestalt
  deshalb zusammen.
- Trageeigenschaften wie in `lean/Horimetrik/Seitentreue.lean`:
  - wertgetragen: Die Werte addieren bzw. multiplizieren sich, der
    Horizont ist frei.
  - gestaltgetragen: $c_{a\oplus b}=c_a+c_b$, und für ⊗ gilt
    $\sum_d c_{a\otimes b,d}W_n(d)=\bigl(\sum_d c_{a,d}W_n(d)\bigr)\bigl(\sum_d c_{b,d}W_n(d)\bigr)$
    für alle $n$. Der Horizont ist frei, solange das Ergebnis
    darstellbar ist.
  - bruchgetragen: $F=V_n/B_n$ addiert bzw. multipliziert sich.

## Beobachtungen vorab (Stand vor den Ergebnissen)

1. Gestalt-⊕ ist nur total, wenn jede Summe von Gestalten in einem
   Horizont darstellbar ist, etwa wenn $b_j\to\infty$. Bei
   beschränkten Basen gibt es keine Gestaltaddition: Im Dezimalsystem
   passt $c_0=9+9$ in keinen Horizont. Dann gibt es nur eine
   Rechenwelt, die Wertwelt.
2. Gestalt-⊗ existiert nur, wenn sich Produkte von Gewichten als
   nichtnegative ganzzahlige Kombinationen von Gewichten schreiben
   lassen (Gegenstück zu S3).
   - Fakultät: die Produktformel.
   - $b_j=2j$: $W_n(d)=2^d n^{\underline d}$, abgeschlossen.
   - $b_j=2^j$: $W(d)W(e)=2^{de}W(d+e)$, abgeschlossen.
   - $b_j=(j+1)^2$: $W_n(d)=\bigl((n+1)^{\underline d}\bigr)^2$, vermutlich nicht abgeschlossen.
3. Der Beweis von (B) nutzt, dass $g\oplus g$ in einen Horizont mit
   anderer letzter Basis ausweichen muss. Bei Plateaus
   ($b_{j+1}=b_j$) braucht das ein anderes $g$.

## Ergebnisse (03.12.2026)

Zwei unabhängige Wege: Rechnerexperimente (Opus,
`programme/experiments_basen.py`, Ausgabe `daten/basen/ergebnisse.txt`)
und Papierbeweise (Fable). Sie stimmen in allen Punkten überein, in
denen sie sich überschneiden.

**Experimente** (Horizonte bis 60, bei $\lfloor\sqrt j\rfloor+2$ bis 200):

| Familie | spaltet | Gestalt-⊕ total | Gestaltprodukt | (B): S31-Satz / (B)-Paar / allgemein | (A): Ketten |
|---|---|---|---|---|---|
| $j+1$ | ja | ja | ja | unerfüllbar (2 / 3 / 2 Instanzen) | erfüllbar |
| $j+2$ | ja | ja | ja | erfüllbar / erfüllbar / unerfüllbar (2) | erfüllbar |
| $2j$ | ja | ja | ja | unerfüllbar (2 / 3 / 2) | erfüllbar |
| $2^j$ | ja | ja | ja | unerfüllbar (2 / 3 / 2) | erfüllbar |
| $(j+1)^2$ | ja | ja | nein | erfüllbar / erfüllbar / unerfüllbar (2) | – |
| $\lfloor\sqrt j\rfloor+2$ | ja | ja | nein | erfüllbar / erfüllbar / unerfüllbar (2) | – |
| Fibonacci | ja | ja | nein | unerfüllbar (2 / 3 / 2) | – |
| $2,3,3,3,\ldots$ | nein | nein | nicht eindeutig | leer | – |
| $10$ | nein | nein | nicht eindeutig | leer bzw. erfüllbar | – |
| $2,3,2,3,\ldots$ | ja | nein | nein | leer | – |

- Die Fakultäts-Kontrolle stimmt: Die Lean-bewiesenen Instanzmengen
  kommen unerfüllbar heraus.
- Der Zeuge $g=X$ braucht $b_1=2$. Bei $b_1\ge3$ passt $g\oplus g=2X$
  noch in Horizont 2. Mit der Maximalziffer $g'=(b_1-1)X$ oder mit
  $a=(2;\,c_0=b_2-1,\,c_1=1)$ scheitert (B) in jeder wachsenden Familie
  an zwei Instanzen.
- Die (A)-Ketten mit $k\le6$, $m\le5$ sind überall erfüllbar. Das
  stützt V14: Auf der Wertseite gibt es keine endlichen Zeugen.

**Papierbeweise (Fable)**, ohne Lean:

1. **Für jedes $b$:**
   - Es gibt kein bruchgetragenes ⊕.
   - Gestalt-⊕ mit Wert-⊗ ist nie beidseitig distributiv. Zwei
     Instanzen genügen: $u\otimes(a\oplus a)=(u\otimes a)\oplus(u\otimes a)=(u\oplus u)\otimes a$
     erzwingt $\mathrm{val}(a\oplus a)=2\,\mathrm{val}(a)$, mit
     $a=(2;\,b_2-1,\,1)$ unmöglich.
   - Gestalt-⊕ mit Bruch-⊗ ist nie linksdistributiv.
2. **Wert-⊕ mit Gestalt-⊗** ist genau dann linksdistributiv, wenn
   $(b_j)_{j\ge2}$ konstant ist, also wenn sich nichts spaltet.
3. **Für $b_j\to\infty$** ist Wert-⊕ mit Bruch-⊗ nie linksdistributiv.
   Damit gilt: **Wachsen die Basen ins Unendliche, ist kein gemischtes
   System distributiv.** Monotonie und $b_1=2$ werden nicht gebraucht.
4. Ein **gradtreues Gestaltprodukt** (Grad $d$ mal Grad $e$ ergibt
   höchstens Grad $d+e$) gibt es bei unbeschränktem $b$ genau dann,
   wenn $b_n=\alpha+q\,b_{n-1}$ für $n\ge3$ gilt (affine Rekursion,
   $\alpha,q\in\mathbb N$, $q\ge1$). *Korrektur vom 03.12.2026:* Ohne
   die Gradbedingung ist die Richtung „nur dann“ nicht bewiesen. Für
   $b_n=b_{n-1}b_{n-2}$ ist $b_n^2=W_n(3)$, das Quadrat von $X$ verlässt
   also den Grad 2. Darunter fallen $b_j=\alpha j+\beta$
   und $b_j=A q^j-\alpha/(q-1)$. Bei $(j+1)^2$, Fibonacci und
   $\lfloor\sqrt j\rfloor+2$ gibt es keins.
5. **Gestalt-⊕ ist total** genau dann, wenn es beliebig lange Fenster
   beliebig großer Basen gibt. Beschränkte Basen haben keine
   Gestaltwelt.
6. **Bruch-⊗ existiert** genau dann, wenn jede Primzahl, die ein $b_j$
   teilt, unendlich viele $b_j$ teilt.
7. Im **Dezimalsystem ist Wert-⊕ mit Bruch-⊗ distributiv**:
   $\oplus=(\max+1,\,x+y)$, $\otimes=(n+m,\,xy)$. Dieses ⊗ ist zugleich
   wert- und bruchgetragen. *Korrektur vom 03.12.2026:* Festkommaarithmetik
   ist das nicht, denn das ⊕ addiert die Ziffernfolgen ohne
   Kommaausrichtung: $(1;5)\oplus(2;25)=(3;30)$.

**Hauptsatz-Vorschlag** (ersetzt V15): Genau zwei Rechenwelten gibt es
genau dann, wenn $b$ unbeschränkt und affin-rekursiv ist. Das gilt
vorerst nur für gradtreue Gestaltprodukte, siehe die Korrektur in
Punkt 4; ohne die Gradbedingung ist es offen. Bei
$b_j\to\infty$ ohne affine Rekursion gibt es die Wertwelt und eine nur
additive Gestaltwelt. Bei konstanter Basis gibt es eine Welt, in der
Wert, Gestalt und Bruch zusammenfallen. Das Fakultätssystem ist der
einfachste Fall ($\alpha=1$, $q=1$).

**Offen (V15′):** Ist Wert-⊕ mit Bruch-⊗ genau dann distributiv
erfüllbar, wenn es eine Multiplikation gibt, die zugleich wert- und
bruchgetragen ist (vermutlich nur bei im Wesentlichen konstanter
Basis)? Zu prüfen an $2,3,2,3,\ldots$ und an unbeschränkten Folgen mit
endlichem $\liminf$.

**Lean (03.12.2026):** `lean/Horimetrik/Basen.lean` formalisiert
$\mathcal H^b$ für jede Basisfolge mit $b_j\ge2$ ($j\ge1$) und beweist:
- die Eindeutigkeit der Darstellung und $V_n<B_n$ (`eq_of_evb_eq`,
  `evb_lt_size`);
- Punkt 1 vollständig:
  - kein bruchgetragenes ⊕ (`not_exists_fracCarriedAdd`, Zeuge ist die
    Maximalziffer von $H_1$);
  - Gestalt-⊕ mit Wert-⊗ scheitert an den zwei Instanzen mit
    $a=(2;\,b_2-1,\,1)$ (`side_fidelity_B_two_instances`);
  - Gestalt-⊕ mit Bruch-⊗ ist nie linksdistributiv
    (`side_fidelity_struct_frac`). Gebraucht werden die $b_1-1$
    Instanzen $u\otimes(e_m\oplus u)$, im Fakultätssystem also eine.
- Das Fakultätssystem ist genau der Fall $b_j=j+1$: `equivHori`
  identifiziert $\mathcal H^{(j+1)}$ mit dem $\mathcal H$ des Buchs, samt
  Werten, Brüchen, $B_n=(n+1)!$ und der Eins $u$.

Review (Fable, 03.12.2026): Die Aussagen treffen Punkt 1 genau. Dazu
eine Beobachtung: Der Bruch-Fall hängt nur an $b_1$, der (B)-Fall nur an
$b_2$. Für den Bruch-Fall genügt jedes Vielfache $m\ge b_1$ der Eins.
Mit der Verdopplungskette $d_{i+1}=d_i\oplus d_i$ reichen deshalb
$\lceil\log_2 b_1\rceil$ Instanzen statt $b_1-1$. Das ist auf Papier
gerechnet, nicht in Lean. Ob eine feste Zahl von Instanzen reicht, ist
offen.

**Nächster Schritt:** Punkt 2 (Wert-⊕ mit Gestalt-⊗ genau dann
linksdistributiv, wenn $(b_j)_{j\ge2}$ konstant ist) und Punkt 3
($b_j\to\infty$ ⇒ Wert-⊕ mit Bruch-⊗ nie linksdistributiv) in Lean.

## Testfamilien

| Familie | $b_j$ | Rolle |
|---|---|---|
| Fakultät | $j+1$ | Referenz |
| verschoben | $j+2$ | erste Basis größer |
| gerade | $2j$ | lineare Basen, Gestaltprodukt vorhanden |
| exponentiell | $2^j$ | schnell, Gestaltprodukt vorhanden |
| quadratisch | $(j+1)^2$ | Gestaltprodukt fraglich |
| langsam | $\lfloor\sqrt j\rfloor+2$ | lange Plateaus |
| Fibonacci | $F_{j+2}$ | nicht polynomial |
| schließlich konstant | $2,3,3,3,\ldots$ | beschränkt |
| konstant | $10$ | keine Spaltung |
| periodisch | $2,3,2,3,\ldots$ | Spaltung ohne Wachstum |
