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
| S11 | Wertseite: Halbring ohne Eins, $h\otimes(1,1)=K_V(h)$ | `HoriV.*` | `Halbringe` |
| S15 | $\sigma(P+Q)\ge\max(\sigma P,\sigma Q)$ | `sigma_le_sigma_add_left` | `Halbringe` |
| S16 | Strukturseite, Dualität: $h\boxtimes(1,1)=K_S(h)$, $K_S$ Homomorphismus | `Hori.boxplus`, `Hori.boxtimes`, … | `Halbringe` |
| S18 | **Seitentreue-Satz**, Fall (A) und (B) | `side_fidelity_A`, `side_fidelity_B` | `Seitentreue` |
| S31 | Seitentreue, nichtkommutativer Fall (B) | `side_fidelity_B_noncomm` | `Seitentreue` |
| S29 | Kein bruchgetragenes ⊕; Wert-⊕ mit Bruch-⊗ unerfüllbar | `not_exists_fracCarriedAdd`, `side_fidelity_value_frac` | `Trilogie` |
| S30 | Struktur-⊕ mit Bruch-⊗ unerfüllbar (dreiseitige Seitentreue) | `side_fidelity_struct_frac` | `Trilogie` |
| S44 | $H_n\cong$ Inversionsfolgen $\cong S_{n+1}$ (Lehmer-Code); $\#\{\sigma=r\}=r\cdot r!$; $\sigma$ als Permutationsstatistik | `toInvSeq_bijective`, `lehmer_bijective`, `card_sigma_eq`, `sigma_eq_inv_stat` | `Inversionsfolgen` |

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
  beschreiben, ist S1 zusammen mit S4.

## Was die Formalisierung ergeben hat

- Alle formalisierten Aussagen halten in der Fassung des Buchs; keine
  musste abgeschwächt oder korrigiert werden.
- **S30 hat einen kürzeren Beweis.** Das Buch braucht Asymptotik und ein
  Schubfachargument. Es reicht $m=2$: Aus $u\otimes(u\oplus u)$
  folgt $2A(T{+}1)=(T{+}1)^{\underline k}$, und weil beide Seiten in
  $H_T$ darstellbar sind, erzwingt die Eindeutigkeit der Hori-Darstellung
  (S1) die Polynomgleichung $2A=X^{\underline k}$ — unmöglich mit
  ganzzahligen Ziffern.
- Im Konstanzschritt von S18 („höchstens ein solcher Punkt“) ersetzt die
  Abschätzung $x^{\underline d}\ge x+1-d$ das Monotonieargument.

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
three-sided version with the fraction identity (S29, S30), and the
inversion-sequence picture (S44: Lehmer code, level counts $r\cdot r!$).
Every theorem depends only on `propext`, `Classical.choice` and
`Quot.sound`. To check that the right things are proved, read
`Horimetrik/Basic.lean` and the theorem statements; the translation
choices are listed above. The formalization found a shorter proof of S30
(no asymptotics: $m=2$ plus uniqueness of the representation suffices).
