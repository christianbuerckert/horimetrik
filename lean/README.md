# Horimetrik in Lean 4

Maschinell geprüfte Beweise der Kernsätze aus *Horimetrik — Zahlen mit
Horizont*. Lean 4 mit Mathlib prüft jeden Beweisschritt. Ein Satz gilt
hier erst, wenn sein Beweis ohne Lücke (`sorry`) durchläuft. Die CI
auf GitHub baut bei jedem Push und bricht ab, sobald ein Satz an einem
`sorry` oder an einem anderen als den drei Standardaxiomen hängt.

*English summary below.*

## Was formalisiert ist

Die IDs verweisen auf das Ergebnisregister [`REGISTER.md`](../REGISTER.md).

| ID | Aussage | Lean | Datei |
|---|---|---|---|
| D1–D4 | Horizont $H_n$, Wertabbildung $V_n$, Strukturpolynom $P_a$, Strukturhorizont $\sigma$, Horiraum $\mathcal H$ | `H`, `V`, `P`, `sigma`, `Hori` | `Basic` |
| S1 | $V_n : H_n \to [0,(n+1)!)$ ist bijektiv; $\lvert H_n\rvert=(n+1)!$ | `V_bijective`, `card_H`, `eq_of_ev_eq` | `Codierung`, `Basic` |
| S2 | Auswertungssatz $V_n(a)=P_a(n+1)$; Rekursion $v_i=(i+1)v_{i-1}+a_i$ | `V_eq_ev`, `V_snoc` | `Codierung` |
| S3 | $\mathcal S$ ist multiplikativ abgeschlossen; Produktformel der fallenden Fakultäten | `exists_ev_mul`, `descFactorial_mul` | `Halbringe` |
| S4 | Darstellbarkeit: $P$ liegt in $H_n$ genau dann, wenn $\sigma(P)\le n$ | `representable_iff`, `exists_encode` | `Codierung` |
| S11 | Wertseite: Halbring ohne Eins, $h\otimes(1,1)=K_V(h)$, $K_V$-Fixpunkte $\cong(\mathbb N,+,\cdot)$ | `HoriV.*`, `HoriV.fixV_*`, `Hori.vadd`, `Hori.vmul` | `Halbringe`, `Koordinaten` |
| S15 | $\sigma(P+Q)\ge\max(\sigma P,\sigma Q)$ | `sigma_le_sigma_add_left` | `Basic` |
| S16 | Strukturseite, Dualität: $h\boxtimes(1,1)=K_S(h)$, $K_S$ Homomorphismus, $K_S$-Fixpunkte $\cong\mathcal S$ | `Hori.boxplus`, `Hori.boxtimes`, `Hori.fixS_*`, … | `Halbringe` |
| S18 | **Seitentreue-Satz**, Fall (A) und (B); (B) schon mit Vertauschbarkeit des einen Paars $(u,g)$ | `side_fidelity_A`, `side_fidelity_B`, `side_fidelity_B_pair` | `Seitentreue` |
| S31 | Seitentreue, nichtkommutativer Fall (B) | `side_fidelity_B_noncomm` | `Seitentreue` |
| S29 | Kein bruchgetragenes ⊕; Wert-⊕ mit Bruch-⊗ unerfüllbar | `not_exists_fracCarriedAdd`, `side_fidelity_value_frac` | `Trilogie` |
| S30 | Struktur-⊕ mit Bruch-⊗ unerfüllbar (dreiseitige Seitentreue) | `side_fidelity_struct_frac` | `Trilogie` |
| S28 | Bruchkoordinate $F=V_n/(n+1)!=\sum a_i/(i+1)!$ (Cantor) | `Hori.frac_eq_digit_sum` | `Koordinaten` |
| S44 | $H_n\cong$ Inversionsfolgen $\cong S_{n+1}$ (Lehmer-Code); $\#\{\sigma=r\}=r\cdot r!$; $\sigma$ als Permutationsstatistik auf $S_{n+1}$ | `toInvSeq_bijective`, `lehmer_bijective`, `card_sigma_eq`, `permStat`, `permStat_eq`, `card_permStat_eq` | `Inversionsfolgen` |
| S45 | **Ein-Punkt-Prinzip:** ist $k\cdot A$ in $H_T$ darstellbar und $A(T+1)=k\ge1$, so ist $A=k$ | `const_of_one_point` | `Basic` |
| S46 | Endliche Zeugen: S30 scheitert an einer Distributivitäts-Instanz, S31 an zweien | `side_fidelity_struct_frac_one_instance`, `side_fidelity_B_two_instances` | `Trilogie`, `Seitentreue` |
| S47 | **Genau zwei Rechenwelten** in einem Satz; alle Trageeigenschaften einzeln erfüllbar (die Unmöglichkeitssätze sind nicht leer) | `exactly_two_worlds`, `nonvacuous` | `Koordinaten` |
| S49 | **Horizonte sind Normkugeln in $\omega^\omega$:** Gestaltordnung = Colex, wohlgeordnet; Wertordnung = Gestaltordnung; Wert = Anzahl kleinerer Gestalten; Einbettung in `Ordinal` unter $\omega^\omega$; Existenz der Darstellung | `Basen.evb_lt_evb_iff`, `Basen.ncard_shapeLt`, `Basen.shapeLt_wellFounded`, `Basen.toOrd_lt_toOrd_iff`, `Basen.toOrd_lt_omega0_opow_omega0`, `Basen.exists_evb_eq` | `Ordnung` |
| S50 | **Goodstein:** Für jede monoton wachsende Basisfolge endet jede Hori-Goodstein-Folge; explizite Schrittformel; die Längenrekursion $F_d(n)=F_{d-1}^{\,b_{n+2-d}}(n)$ gibt den Endhorizont | `Basen.goodstein`, `Basen.goodstein_fak`, `Basen.goodsteinStep_c`, `Basen.goodsteinLength_unit`, `Basen.goodsteinLength_eq_iterGF` | `Ordnung`, `GoodsteinLaenge` |
| S53 | **Ackermann-Wachstum:** $A(d,k)+d\le F_d(k+d)<A(3d+1,k+d)$ im Fakultätssystem; jedes $F_d$ primitiv-rekursiv; die Länge entlang der Diagonale übersteigt schließlich jede primitiv-rekursive Funktion | `Basen.ack_add_le_gF`, `Basen.gF_fak_lt_ack_three`, `Basen.nat_primrec_gF_fak`, `Basen.exists_lt_goodsteinLength`, `Basen.not_nat_primrec_goodsteinLength` | `GoodsteinWachstum`, `GoodsteinSchranke`, `GoodsteinSatz` |
| S54 | **Schwelle:** Falle im festen Horizont; bei logarithmischen Basen sind die Goodstein-Längen primitiv-rekursiv beschränkt, im Fakultätssystem nicht | `Basen.goodsteinLength_le_evb`, `Basen.goodsteinLength_log2_lt`, `Basen.exists_primrec_bound_log2`, `Basen.not_exists_primrec_bound_fak` | `GoodsteinSchwelle` |
| S57 | **Schwelle, beide Seiten:** allgemeines Fallenkriterium; polynomiale Basen ($b_j^p\ge j$) haben keine primitiv-rekursive Schranke, Beispiel Wurzel-Basis | `Basen.exists_primrec_bound_of_trap`, `Basen.ack_pow_le_gF`, `Basen.not_exists_primrec_bound_of_pow`, `Basen.not_exists_primrec_bound_sqrt` | `GoodsteinPolynom` |
| S55 | **Endhorizont = Hardy-Hierarchie** zu $(\alpha+\omega^{d+1})[n]=\alpha+\omega^d\cdot b_{n+1-d}$, mit Eindeutigkeit | `Basen.gEnd_succ`, `Basen.gEnd_limit`, `Basen.goodsteinLength_eq_gEnd`, `Basen.hardy_unique` | `GoodsteinHardy` |
| S56 | **Erbliche Norm bis $\varepsilon_0$:** endliche Kugeln (1, 2, 6, 192), erbliche Goodstein-Folgen enden, das alte System ist eingebettet | `Erblich.ball_finite`, `Erblich.ncard_ball_three`, `Erblich.goodstein`, `Erblich.nsigma_ofShape`, `Erblich.ofShape_lt_ofShape_iff` | `Erblich` |
| S48, Punkt 1 | **Beliebige Basisfolgen** $b_j\ge2$: Eindeutigkeit der Darstellung, $V_n<B_n$; kein bruchgetragenes ⊕; Gestalt-⊕ mit Wert-⊗ scheitert an zwei Instanzen, ist also nie beidseitig distributiv; Gestalt-⊕ mit Bruch-⊗ nie linksdistributiv; das Fakultätssystem ist der Fall $b_j=j+1$ | `Basen.eq_of_evb_eq`, `Basen.evb_lt_size`, `Basen.not_exists_fracCarriedAdd`, `Basen.side_fidelity_B_two_instances`, `Basen.side_fidelity_B_noncomm`, `Basen.side_fidelity_struct_frac`, `Basen.equivHori` | `Basen` |

Alle Sätze hängen nur an den drei Standardaxiomen von Lean/Mathlib
(`propext`, `Classical.choice`, `Quot.sound`); das prüft
[`scripts/Axiome.lean`](scripts/Axiome.lean).

**Nicht formalisiert** sind unter anderem die Grenzraumsätze (S8), das
Kompaktifizierungsmonoid (S5, S6, S20, S21), die Asymptotik (S22, S34,
S36, S38), der Interchange-Defekt (S24–S27, S32, S35), das Tiefengesetz
(S33), der Horizontkalkül (S39–S42) und die #P-Einordnung (S43). Für sie
gelten weiter die Papierbeweise im Buch (Anhang B) und die exhaustiven
Prüfungen in `programme/`.

## Prüfen, ob das Richtige bewiesen ist

Lean garantiert, dass die Beweise stimmen. Ob die Aussagen das meinen,
was das Buch meint, muss ein Mensch lesen. Dafür reichen
[`Horimetrik/Basic.lean`](Horimetrik/Basic.lean) (die Definitionen) und
die Aussagen der Sätze aus der Tabelle; die Beweise selbst muss niemand
lesen. Die Übersetzung trifft diese Entscheidungen:

- Ein Strukturpolynom $P=\sum c_d X^{\underline d}$ ist seine
  Koeffizientenfolge `c : ℕ →₀ ℕ` in der Basis der fallenden Fakultäten;
  `ev c x` ist $P(x)$.
- Ein Element von $\mathcal H$ ist ein Paar aus Horizont `n` und
  Strukturpolynom `c` mit $\sigma(c)\le n$; sein Wert ist $P(n+1)$.
  Dass das mit der Ziffern-Definition von $V_n$ übereinstimmt, ist S2
  (`V_eq_ev`).
- „Strukturgetragenes ⊗“ heißt: $P_{a\otimes b}(x)=P_a(x)\cdot P_b(x)$
  für alle $x\in\mathbb N$. Das ist gleichwertig zur Gleichheit der
  Polynome, weil Strukturpolynome durch ihre Werte bestimmt sind
  (`ev_injective`).
- „Für beliebige Selektoren“ heißt: Die Sätze sprechen über **alle**
  Funktionen `Hori → Hori → Hori` mit der jeweiligen Trageeigenschaft,
  also über jede Wahl der Horizontregeln.
- Die Wertseite (S11) rechnet in Wertkoordinaten $(n,x)$ mit
  $x<(n+1)!$ (`HoriV`). Dass beide Koordinaten dasselbe $\mathcal H$
  beschreiben, beweist `Hori.toV_bijective`; `Hori.vadd`, `Hori.vmul`
  sind die Wertoperationen auf $\mathcal H$ selbst.
- Die Bruchkoordinate ist als $F=V_n/(n+1)!$ definiert; dass das die
  Ziffernsumme $\sum a_i/(i+1)!$ ist, beweist `Hori.frac_eq_digit_sum`.
- Ein Unmöglichkeitssatz wäre leer, wenn schon seine
  Trageeigenschaften für sich unerfüllbar wären. `nonvacuous` zeigt,
  dass jede einzeln erfüllbar ist; erst die Distributivität scheitert.

## Was die Formalisierung ergeben hat

- Alle formalisierten Aussagen halten in der Fassung des Buchs; keine
  musste abgeschwächt oder korrigiert werden.
- **S30 hat einen kürzeren Beweis.** Das Buch braucht Asymptotik und ein
  Schubfachargument. Es reicht $m=2$: Aus $u\otimes(u\oplus u)$
  folgt $2A(T{+}1)=(T{+}1)^{\underline k}$, und weil beide Seiten in
  $H_T$ darstellbar sind, erzwingt die Eindeutigkeit der Hori-Darstellung
  (S1) die Polynomgleichung $2A=X^{\underline k}$ — unmöglich mit
  ganzzahligen Ziffern.
- **Ein Punkt genügt (S45).** Das Buch treibt in S18 und S31 Horizonte
  ins Unendliche („multipliziert man … mit immer größeren Konstanten“).
  Es reicht eine Konstante: Ist $k\cdot A$ in $H_T$ darstellbar und
  $A(T+1)=k$, liegen $A$ und die Konstante $k$ beide in $H_T$, und die
  Eindeutigkeit der Hori-Darstellung entscheidet an einem Punkt.
  Dasselbe Prinzip trägt den kurzen S30-Beweis und steckt im Buch schon im
  Tiefengesetz (S33).
- **Endliche Zeugen (S46).** Die Mischfälle mit strukturgetragenem ⊕
  scheitern an festen Gleichungen: S30 an der einen Instanz
  $u\otimes(u\oplus u)$, S31 an zwei:
  $u\otimes(g\oplus g)=(u\otimes g)\oplus(u\otimes g)=(u\oplus u)\otimes g$. Fall (B) braucht statt voller
  Kommutativität nur $u\otimes g=g\otimes u$. Für die Fälle mit
  wertgetragenem ⊕ (S18 A, S29) wird vermutet, dass es solche endlichen
  Zeugen nicht gibt (V14 in [`conjectures.md`](../conjectures.md)).
- **Seitentreue gilt nicht nur für Fakultäten (S48).** Für jede
  Basisfolge $b_j\ge2$ scheitern die Mischfälle mit gestaltgetragenem ⊕
  (`Basen.lean`): Wert-⊗ an den zwei Instanzen
  $u\otimes(a\oplus a)=(u\otimes a)\oplus(u\otimes a)=(u\oplus u)\otimes a$
  mit $a=(2;\,b_2-1,\,1)$, Bruch-⊗ an $b_1-1$ Instanzen der
  Linksdistributivität. Der Buchzeuge $g=X$ funktioniert nur, weil
  $b_1=2$ ist. Die übrigen Punkte von S48 (affine Rekursion, genau zwei
  Welten) sind noch Papierbeweise.
- **Erratum im Buch** (Anhang J, Beweis von S44): „die Ziffern oberhalb
  Position $r$ sind erzwungen null“ ist falsch herum; erzwungen null sind
  die führenden Positionen $i\le n-r$. Die Zählung $r\cdot r!$ stimmt.

## Bauen

```sh
cd lean
lake exe cache get      # vorgebautes Mathlib laden (~5 GB)
lake build
lake env lean scripts/Axiome.lean
```

Lean v4.36.0, Mathlib v4.36.0. Lizenz: [MIT](LICENSE), wie `programme/`.

Die Lean-Dateien sind im Dezember 2026 mit Claude (Anthropic) entstanden.
Ob die Beweise stimmen, hängt deshalb gerade nicht am Vertrauen in Autor
oder KI: Lean prüft jeden Schritt selbst.

---

## English summary

Machine-checked proofs (Lean 4 + Mathlib) of the core results of
*Horimetrik — numbers with a horizon*: the encoding theorems (S1, S2,
S4), the product formula and closure of the structure semiring (S3), the
two side-pure semirings with the value/structure duality (S11, S15, S16),
the **side-fidelity theorem** in all its forms (S18, S31) including the
three-sided version with the fraction identity (S29, S30), the whole
classification as one theorem (`exactly_two_worlds`, with a proof that
the hypotheses are not vacuous), and the inversion-sequence picture
(S44: Lehmer code, level counts $r\cdot r!$ on $S_{n+1}$), and the
mixed cases with structure-carried ⊕ for **arbitrary base sequences**
$b_j\ge2$ (`Basen.lean`, S48 point 1): these cases fail for every base
sequence, not only for factorials. `Ordnung.lean` shows that shapes are
ordinals below $\omega^\omega$, that the value is the rank within a
horizon, and that Goodstein sequences for non-decreasing mixed bases
terminate (S49, S50). The `Goodstein*` files prove their length
recursion and that in the factorial system the lengths are
Ackermannian: each fixed degree is primitive recursive, the diagonal
eventually exceeds every primitive recursive function (S53). Further
files show that the final horizon is exactly a Hardy hierarchy (S55),
that unbounded bases alone do not suffice (logarithmic bases give
primitive recursive lengths, S54), and that the norm extends to the
ordinals below $\varepsilon_0$ with finite balls and terminating
hereditary sequences (S56).
Every theorem depends only on `propext`, `Classical.choice` and
`Quot.sound`. To check that the right things are proved, read
`Horimetrik/Basic.lean` and the theorem statements; the translation
choices are listed above. The formalization led to new mathematics: a
**one-point principle** (S45) — uniqueness of the Hori representation
decides a polynomial identity at a single point — which replaces every
"drive the horizon to infinity" argument in the side-fidelity proofs, and
**finite witnesses** (S46): the structure-⊕ mixed cases already fail on
one resp. two instances of distributivity.
