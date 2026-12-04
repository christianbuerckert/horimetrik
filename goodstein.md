# Goodstein-Folgen in der Horimetrik

Arbeitsdokument, Stand 04.12.2026. Es fasst zusammen, was über das
Enden und die Länge der Hori-Goodstein-Folgen bewiesen ist. Ein
Goodstein-Schritt hält die Gestalt fest, erhöht den Horizont um eins
und zieht dann vom Wert eins ab (`einbettung.md`, E2).

**Status der Aussagen:**
- **Lean:** maschinengeprüft, nur Standardaxiome.
- **Papier:** Beweis aus dieser Arbeitssitzung (Fable), numerisch
  kontrolliert. Ein unabhängiges Gutachten (Opus, 04.12.2026) hat beide
  Ausarbeitungen Schritt für Schritt geprüft und mit eigenen Skripten
  nachgerechnet. Die Korrekturen aus dem Gutachten sind eingearbeitet.
  Die Ausarbeitungen liegen noch nicht im Repo.

Zwei der Ideen stammen von GPT (OpenAI): das Gegenbeispiel mit
logarithmischen Basen über einen festen Horizont und die erbliche Norm.

## 1. Länge und Wachstum (Lean, S50 und S53)

Für jede monotone Basisfolge erreicht die Folge ab der Einheitsgestalt
vom Grad $d$ im Horizont $n$ die 0 im Horizont $F_d(n)$, mit
$F_0(n)=n+1$ und $F_d(n)=F_{d-1}^{\,b_{n+2-d}}(n)$. Im Fakultätssystem
gilt $A(d,k)+d\le F_d(k+d)<A(3d+1,k+d)$. Jedes $F_d$ ist
primitiv-rekursiv, die Länge entlang der Diagonale übersteigt
schließlich jede primitiv-rekursive Funktion. Einzelheiten stehen in
`einbettung.md` und in Part II des Papers.

## 2. Exakt: der Endhorizont ist eine Hardy-Hierarchie (Lean, S55)

Der Endhorizont $\mathrm{gEnd}(c,n)$ erfüllt

1. $\mathrm{gEnd}(0,n)=n$,
2. $\mathrm{gEnd}(c+1,n)=\mathrm{gEnd}(c,n+1)$,
3. $\mathrm{gEnd}(\alpha+\omega^{d+1},n)=\mathrm{gEnd}(\alpha+\omega^d\cdot b_{n+1-d},\,n)$.

Das ist die Hardy-Hierarchie zu den Fundamentalfolgen
$(\alpha+\omega^{d+1})[n]=\alpha+\omega^d\cdot b_{n+1-d}$. Jede Funktion
mit diesen drei Gesetzen ist gleich dem Endhorizont (`hardy_unique`).
Die Basen stehen als Faktor in den Fundamentalfolgen. Deshalb bestimmt
ihr Wachstum das Wachstum der Längen.

## 3. Die Schwelle (S54 und der Kern von S57 in Lean, Rest Papier)

**Lean:**
- **Falle im festen Horizont** (`goodsteinLength_le_evb`): Gilt
  $n+V_H(c)\le H$, dann ist die Länge ab $(n,c)$ höchstens $V_H(c)$.
  Alle Gestalten der Folge liegen dann im Horizont $H$, und dort sinkt
  der Wert in jedem Schritt.
- **Logarithmische Basen** $b_j=\lfloor\log_2 j\rfloor+2$: Jede Länge ab
  Horizont $n$ ist kleiner als $2^{4(n+1)^2}$
  (`goodsteinLength_log2_lt`). Die Basen sind unbeschränkt, die Längen
  trotzdem primitiv-rekursiv beschränkt.
- **Fakultätssystem:** Es gibt keine primitiv-rekursive Schranke in
  Abhängigkeit vom Horizont (`not_exists_primrec_bound_fak`).

- **Allgemeines Fallenkriterium** (`exists_primrec_bound_of_trap`):
  Gibt es zu jedem $n$ primitiv-rekursiv ein $H$ mit $b_H^n+n\le H$,
  dann sind die Längen primitiv-rekursiv beschränkt.
- **Polynomiale Basen** (`ack_pow_le_gF`,
  `not_exists_primrec_bound_of_pow`): Aus $b_j^p\ge j$ für alle $j$
  folgt $A(d,k)^p+p+d-1\le F_{p+d}(k^p+p+d-1)$, und es gibt keine
  primitiv-rekursive Schranke. Beispiel ist die Wurzel-Basis
  $\lfloor\sqrt j\rfloor+2$ (`not_exists_primrec_bound_sqrt`).

Unbeschränkte Basen allein genügen also nicht. Es kommt darauf an, wie
schnell sie wachsen: logarithmisch ist harmlos, polynomial ist
Ackermann-artig.

**Papier:** Sei $J_p$ das größte $J$ mit $b_j^p\ge j$ für alle
$1\le j\le J$, und $E(n)$ der größte Endhorizont über alle Starts im
Horizont $n$.
- **Satz A:** $E(n)\le n-1+J_{n+1}/2$.
- **Satz B** steht inzwischen in Lean, siehe oben.
- **Satz C (Phasenübergang):** Die Längen sind genau dann
  primitiv-rekursiv beschränkt, wenn alle $J_p$ endlich sind und
  $p\mapsto J_p$ primitiv-rekursiv beschränkt ist.
- Es zählt der erste Austritt aus der Wurzelschranke, nicht das
  Wachstum überall.

Das Gutachten bestätigt die Sätze A und C und das Plateau-Beispiel;
die Beweise sind vollständig.

**Bekanntheit**, im Gutachten an den Quellen geprüft:
- Satz B ist im Kern bekannt. Kojman und Omri (arXiv:math/0505086,
  Claim 2.6) zeigen Ackermann-Wachstum für die Iteration mit
  $\lfloor n^{1/t}\rfloor$ mit derselben Technik. Die Zeitschriftenfassung
  ist Kojman, Lee, Omri, Weiermann, JCTA 115 (2008).
- Omri und Weiermann, APAL 158 (2009), behandeln genau diesen Typ von
  Schwelle zwischen primitiv-rekursiv und Ackermann-artig. Gelesen ist
  davon nur die Zusammenfassung.
- Eigen ist erkennbar nur die Bedingung über den ersten Austritt $J_p$
  statt über das letzte Überschreiten, und die Fassung für ein
  Stellenwertsystem.

## 4. Die erbliche Fassung bis $\varepsilon_0$ (S56 Lean, S58 Papier)

Die Norm wird auf Cantor-Normalformen unter $\varepsilon_0$
fortgesetzt:

$$\sigma(0)=0,\qquad\sigma\Bigl(\sum_i\omega^{\alpha_i}c_i\Bigr)=\max_i\bigl(\sigma(\alpha_i)+c_i\bigr).$$

**Lean** (`Erblich.lean`, auf Mathlibs Ordinalnotationen):
- Die Kugeln $B_n=\{\sigma\le n\}$ sind endlich, mit
  $\lvert B_{n+1}\rvert=\prod_{\gamma\in B_n}(n+2-\sigma(\gamma))$ und
  den Größen 1, 2, 6, 192.
- Jede erbliche Goodstein-Folge endet.
- Das alte System liegt darin: Für Gestalten mit endlichen Exponenten
  stimmen Norm und Ordnung überein.

**Lesart:** $B_n$ ist wieder ein gemischtes Stellenwertsystem. Die
Stellen sind mit den Ordinalzahlen der vorigen Kugel nummeriert, die
Stelle $\gamma$ hat den Ziffernbereich $0,\ldots,n-\sigma(\gamma)$.

**Papier:**
- Exakte Rekursion: $f_\gamma(n)=f_\delta^{\,n+2-\sigma(\delta)}(n)$ für
  $f_\gamma=h_{\omega^\gamma}$ und $\delta=P_n(\gamma)$.
- Die Längen sind zwischen Stufen der Wainer-Hierarchie eingeschlossen,
  die Diagonale liegt über $F_{\varepsilon_0}(\lfloor\sqrt n\rfloor-2)$.
- **Folgerung:** Die Peano-Arithmetik beweist nicht, dass alle
  erblichen Hori-Goodstein-Folgen enden. Der Schluss benutzt den
  Klassifikationssatz: Jede in PA beweisbar totale Funktion liegt
  schließlich unter $H_{\varepsilon_0}$. Das Gutachten hat ihn an einer
  Quelle nachgelesen (Fernández-Duque und Weiermann, arXiv:2203.07758,
  Abschnitt 10).

**Urteil des Gutachtens:** Der Beweis trägt mit Korrekturen, keine
Aussage war falsch. Es fehlte ein Lemma, nämlich dass $h_\alpha(n)$
auch im Argument $n$ monoton ist, dazu kamen zwei kleinere Lücken in
Hilfsaussagen. Alle drei sind am 04.12.2026 geschlossen. Die Lücke
betraf nur die obere Schranke, nicht den Weg zur Unabhängigkeit.

**Stand nach der Korrektur:** Die Beweiskette bis zur Unabhängigkeit ist
vollständig, bis auf zwei zitierte Standardsätze: den
Klassifikationssatz und die Monotonie der Wainer-Funktionen im
Argument. Formalisiert ist das Wachstum nicht. Die numerischen Tests zu
den Schranken sind schwach, weil fast alle Werte jenseits von $10^{60}$
liegen.

**Einordnung:** Der beweistheoretische Gehalt ist Standard
(normbeschränkter Abstieg in $\varepsilon_0$). Neu wäre höchstens die
Lesart als Stellenwertsystem. Die Arithmetik des alten Systems,
insbesondere das Gestaltprodukt, überträgt sich nicht erkennbar.

## Offen

- Die korrigierten Ausarbeitungen zu S57 und S58 ins Repo aufnehmen.
- Omri–Weiermann 2009 und Meskens–Weiermann 2015 im Volltext lesen,
  bevor etwas als neu bezeichnet wird.
- Das Wachstum der erblichen Fassung ist nicht formalisiert.
- Die genaue Stufe bei polynomialen Basen: Satz B verschenkt etwa zwei
  Stufen.
