# Ergebnisregister der Horimetrik

Zentrale Tafel aller Ergebnisse. Jede Zeile hat eine stabile ID, einen
Status und einen Zielort im Buch. Neue Ergebnisse werden hier
eingetragen, bevor sie irgendwo anders verwendet werden.

Seit 0.28 (Dezember 2026) sind D1–D4, S1–S4, S11, S15, S16, S18, S29–S31
und S44 zusätzlich in Lean 4 maschinell geprüft, seit 0.29 auch S28 (Ziffernsumme),
S45–S47 (`lean/README.md`).

Statuscodes: **bewiesen** · **Skizze** (Beweisidee vorhanden, Ausarbeitung
fehlt) · **vermutet** · **widerlegt** · **verworfen** · **offen**

## Definitionen

| ID | Inhalt | Quelle | Buchkapitel |
|---|---|---|---|
| D1 | Horizont \(H_n\), Ziffernbedingung \(0\le a_i\le i\) | Spez. 1.1 | 2 |
| D2 | Wertabbildung \(V_n\), Codierung \(E_n\) | Spez. 1.2/1.4 | 2 |
| D3 | Strukturpolynom \(P_a\) in fallender Fakultätsbasis | Spez. 2.2 | 4 |
| D4 | Strukturhorizont \(\sigma\), vollständiger Horiraum \(\mathcal H=\{(n,P)\mid n\ge\sigma(P)\}\) | Spez. 4.1/4.3 | 4 |
| D5 | strukturtreue Erweiterung \(Z\), werttreuer Lift \(L\) | Spez. 5.1/5.2 | 3 |
| D6 | Kompaktifizierungen \(K_S\), \(K_V\); Minimalhorizont \(\mu\) | Spez. 8.1–8.3 | 5 |
| D7 | Horizontableitung \(\Delta\), Hori-Dimension \(\dim_H\) | Spez. 9.1/9.4 | 4 |
| D8 | Produkthöhenfunktion \(\beta(r,s)\) | Spez. 11.2 | 6 |
| D9 | Defektzählung \(D(n)\), Fixpunktzählung \(F(n)\) | Anhang A.4–A.6 | 6 |
| D10 | Horizontkalkül \(\Gamma_T(r_1,\ldots,r_k)=\max\sigma(T(P_1,\ldots,P_k))\) | Anhang H.0 | 4 |

## Sätze und Lemmata

| ID | Aussage | Status | Quelle | Buchkapitel |
|---|---|---|---|---|
| S1 | \(V_n\) ist Bijektion auf \([0,(n+1)!)\) | bewiesen (13.07.2026) | Spez. 1.3 | 2 |
| S2 | Auswertungssatz \(V_n(a)=P_a(n+1)\) | bewiesen | Spez. 2.3 | 4 |
| S3 | \(\mathcal S\) ist kommutativer Halbring (Produktformel fallender Fakultäten) | bewiesen | Spez. 3.2 | 4 |
| S4 | Darstellbarkeitskriterium \(n\ge\sigma(P)\) | bewiesen | Spez. 4.2 | 4 |
| S5 | Idempotenz \(K_S^2=K_S\), \(K_V^2=K_V\) | bewiesen | Spez. 8.4 | 5 |
| S6 | \(K_SK_V\ne K_VK_S\) (minimal: \(010_{H_3}\)) | bewiesen | Spez. 8.5, G1 | 5 |
| S7 | \(\Delta\)-Kalkül: Wertänderung unter \(Z\) ist \(\Delta P(n+1)\); \(\mathbb N=\ker\Delta\) | bewiesen | Spez. 9.2–9.6 | 4 |
| S8 | Grenzraumsätze: \(\varinjlim Z\cong\mathcal S\), \(\varinjlim L\cong\mathbb N_0\) | bewiesen (13.07.2026) | Spez. 6.1/6.2 | 3 |
| S9 | Additionshöhe: \(\max\sigma(P+Q)=r+s\) | bewiesen | Anhang A.1 | 6 |
| S10 | Fixpunktzählung: je \(n\cdot n!\) für \(K_S\) und \(K_V\) | bewiesen | Anhang A.2 | 5 |
| S11 | Konservativ-kompakter Halbring; \(h\otimes 1=K_V(h)\); \(\mathbb N_0\) als Eck | bewiesen | Anhang A.3 | 5 |
| S12 | Exzess-Koordinaten: \(\mathcal H\cong\mathbb N_0\times\mathbb N_0\) via \((n,x)\mapsto(x,n-\mu(x))\), kanonisch | bewiesen | Anhang B.2 | 5 |
| S13 | Produktprinzip: jede Halbringstruktur auf dem Exzess liefert gesetzestreue Hori-Arithmetik; tropisch \(\to\) Eins ohne absorbierende Null, arithmetisch \(\to\) Eins und absorbierende Null | bewiesen | Anhang B.3/B.4 | 5 |
| S14 | A.3 ist keine Produktstruktur (erste gekoppelte Arithmetik) | bewiesen | Anhang B.5 | 5 |
| S15 | \(\sigma\)-Additionsmonotonie: \(\sigma(P+Q)\ge\max(\sigma P,\sigma Q)\) | bewiesen | Anhang C.1 | 5 |
| S16 | Dualitätssatz: Spiegel-Halbring mit \(h\boxtimes(1,1)=K_S(h)\), \(K_S\) Homomorphismus, Eck \(\cong\mathcal S\); beantwortet V8 positiv | bewiesen | Anhang C.2/C.3 | 5 |
| S17 | **Seitentreue erster Stufe:** In der natürlichen 16er-Familie sind genau A.3 und C.2 gesetzestreu; keine Seitenmischung ist möglich | bewiesen (13.07.2026) | Anhang D.1 | 5 |
| S18 | **Seitentreue-Satz (voll):** keine seitengemischte Arithmetik für BELIEBIGE Selektoren; Fall A stirbt an Distributivität allein, Fall B an Distributivität + Kommutativität; Klassifikation vollständig | bewiesen (13.07.2026) | Anhang E | 5 |
| S19 | Schalensprung-Lemma: \(\sigma(P_a)<n \iff\) keine Ziffer maximal \(\iff a=Z(b)\); \(D(n)\) zählt Schalenspringer; erzeugende Funktion | bewiesen (13.07.2026, GPT-Vorschlag) | Anhang F.1 | 6 |
| S20 | Stabilitätslemma: \(K_S\) erhält Wertkompaktheit; Relation \(VSV=SV\) | bewiesen (13.07.2026, GPT-Vorschlag) | Anhang F.2 | 5 |
| S21 | Kompaktifizierungsmonoid: genau 6 Elemente, 5 Idempotente (\(VS\) nicht!), Hecke–Kiselman-Nachbarschaft | bewiesen (13.07.2026) | Anhang F.2 | 5 |
| S22 | Asymptotiksatz: \(m_g/(g+2)!\to1\) mit expliziten Schranken \((g+2)!/c_g\le m_g+1\le(g+2)!\) | bewiesen (13.07.2026) | Anhang F.3 | 6 |
| S23 | Ziffernformel: \(N(n)=\sum_{p\le P}\min(d_p,p)\,n!/p!\) über die Eigen-Darstellung von \(n!\); löst das \(n!/2\)-Phänomen auf, reduziert V3 auf die Ziffern von \(n!\) | bewiesen (13.07.2026) | Anhang F.6 | 6 |
| S24 | Rekursionsformel \(z_n(x)=r+(n+2)z_{n-1}(q)\) für den Nullerweiterungswert | bewiesen | Anhang F.7a | 8 |
| S25 | \(z_n\) strikt monoton in \(x\) | bewiesen | Anhang F.7b | 8 |
| S26 | Multiplikationslemma: \(z_\ell(cy)\ge(c+1)z_\ell(y)\) für \(c\ge\ell+2\); Regime-Grenze scharf | bewiesen (13.07.2026) | Anhang F.8b | 8 |
| S27 | **Interchange-Positivität** \(\Omega\ge0\) (vormals V11) | bewiesen (13.07.2026) | Anhang F.8c | 8 |
| S28 | Cantor-Koordinate: \(V_n=(n+1)!\,F\); dritte Erweiterung \(R\) (bruchtreu, Wert \(	imes(n+2)\)); \(R\)-Limes = endliche Fakultätsbrüche; drei Identitäten paarweise verschieden | bewiesen (13.07.2026, angestoßen durch externes Review) | Anhang G | 3 |
| S29 | Dreiseitige Seitentreue, Teil 1: kein reiner Bruchhalbring (Bruch-⊕ nie total); Wert-⊕ + Bruch-⊗ unerfüllbar (Fakultätsquotienten-Argument) | bewiesen (13.07.2026) | Anhang G.4 | 8 |
| S30 | **Trilogie-Schlussstein:** Struktur-⊕ + Bruch-⊗ unerfüllbar (Halbkoeffizienten-Obstruktion 2A(Y)=Y^k̲); dreiseitige Seitentreue VOLLSTÄNDIG | bewiesen (13.07.2026) | Anhang G.5 | 5/8 |
| S31 | **V10 geschlossen:** nichtkommutativer Mischfall B unter beidseitiger Distributivität unmöglich (Spiegelkette via Rechts-Distributivität) | bewiesen (13.07.2026) | Anhang E.5 | 5 |
| S32 | Gleichheitsfälle: \(\Omega=0\iff\) Übertragsfreiheit + scharfes Multiplikationslemma; semi-geschlossene Zählformel (exakt n=1..8) | bewiesen (13.07.2026) | Anhang F.9 | 8 |
| S33 | **Tiefengesetz-Gleichheit:** \(\min_{	ext{Schale }m}\delta=-g(m)\); Zeuge = Terminaldarstellung von \(M_{s_{\min}}(m{+}1)\) | bewiesen (13.07.2026) | Anhang F.10 | 6 |
| S34 | β-Reduktionssatz: \(\lneta(r,r)=\ln\max_tinom{r-1}{t}^2(r{-}1{-}t)!+O(\log r)\) | bewiesen (13.07.2026) | Anhang F.11 | 6 |
| S35 | Ziffernentfaltung der Scharfheit: tight-Rekursion mit \(er\le\ell\) + Übertragsfreiheit pro Ebene; O(n)-Ziffernkriterium für \(\Omega=0\) | bewiesen (13.07.2026) | Anhang F.9c | 8 |
| S36 | **β-Asymptotik:** \(\ln(eta(r,r)/r!)=2\sqrt r+O(\log r)\) — elementar (Konkavitätsschranke + Ein-Variablen-Minimum) | bewiesen (13.07.2026) | Anhang F.12 | 6 |
| S37 | Ein-Ziffern-Fakultäten vollständig: \(n=(i{+}1)!/d-1\), \(1\le d\le i\); genau \(i\) pro Position; achte OEIS-unbekannte Folge | bewiesen (13.07.2026) | Anhang F.13 | 8 |
| S38 | Nullzähler-Schranke: \(\#\{\Omega{=}0\}\le(n{+}1)^{n+1}/n!\); Gleichgültigkeit fällt wie \(e^{-(1+o(1))n\ln n}\) | bewiesen (13.07.2026) | Anhang F.14 | 8 |
| S39 | **Extremalprinzip:** für koeffizientenmonotone Operatoren gilt \(\Gamma_T(r_1,\ldots,r_k)=\sigma(T(M_{r_1},\ldots,M_{r_k}))\); verallgemeinert das \(\beta\)-Reduktionsargument | bewiesen (14.07.2026, GPT-Vorschlag) | Anhang H.1 | 4 |
| S40 | **Differenzüberlauf:** \(\Gamma_\Delta(r)=\lfloor(r{+}1)^2/4\rfloor-1\) für \(r\ge2\); \(\Delta\) senkt den Grad, erhöht die Kapazität quadratisch | bewiesen (14.07.2026, exhaustiv bestätigt bis \(r=8\)) | Anhang H.2 | 4 |
| S41 | **Kompositionsabschluss:** \(\mathcal S\) ist unter \(\circ\) abgeschlossen (Positivität + Ganzzahligkeit via freier \(S_m\)-Wirkung); \(\circ\) beidseitig koeffizientenmonoton, also \(\Gamma_\circ(r,s)=\sigma(M_r\circ M_s)\); Diagonale \(1,4,23,6541,\ldots\) = neunte OEIS-unbekannte Folge | bewiesen (14.07.2026, exhaustiv bestätigt \(r,s\le4\)) | Anhang H.5 | 4 |
| S42 | **Shift-Überlauf:** \(\Gamma_E(r)=r+\lfloor r^2/4\rfloor=\Gamma_\Delta(r{+}1)\) — Verschieben kostet wie Ableiten einen Horizont höher | bewiesen (14.07.2026) | Anhang H.6 | 4 |
| S43 | **Hori-#P-Satz:** \(P\circ f\in\#P\) für \(f\in\#P\), \(P\in\mathcal S\) (elementarer Zeugen-Tupel-Beweis; folgt auch aus binomial-good, Ikenmeyer–Pak FOCS 2022); \(\mathcal S\subsetneq\) binomial-good via \(d!\mid b_d\) = geordnet statt ungeordnet; σ = **Zählbreite**, \(\mathcal C_r\) = endliche \#P-Operator-Hierarchie der Größe \((r{+}1)!\) | bewiesen (14.07.2026, GPT-Einordnung) | Anhang I | 4 |
| S44 | **Inversionsfolgen-Einordnung:** \(H_n\cong\) Inversionsfolgen der Länge \(n{+}1\cong S_{n+1}\); \(\sigma(P_a)=n-\min_{e_j>0}((j{-}1)-e_j)\) als Permutationsstatistik; Niveauzählung \(\#\{\sigma=r\}=r\cdot r!\); \(\mathcal F_r\) = Hauptideal unter \(M_r\) im distributiven Gitter (middle order) | bewiesen (14.07.2026, exhaustiv bis \(n=6\)) | Anhang J | 9 |
| S45 | **Ein-Punkt-Prinzip:** ist \(k\cdot A\) in \(H_T\) darstellbar und \(A(T{+}1)=k\ge1\), so ist \(A\) die Konstante \(k\) — die Eindeutigkeit der Hori-Darstellung entscheidet an einem einzigen Punkt. Ersetzt die Unendlichkeitsargumente in Anhang E (S18, S31) und G.5 (S30); dasselbe Prinzip steckt im Tiefengesetz-Beweis (S33) | bewiesen (03.12.2026, Lean `const_of_one_point`; aus dem Fable-Review der Formalisierung) | Lean `Basic` | 5 (Anhang E, noch nicht im Buch) |
| S46 | **Endliche Zeugen der Strukturseite:** Struktur-⊕ mit Bruch-⊗ scheitert an der einen Instanz \(u\otimes(u\oplus u)\); Struktur-⊕ mit Wert-⊗ an zwei Instanzen, \(u\otimes(g\oplus g)=(u\otimes g)\oplus(u\otimes g)=(u\oplus u)\otimes g\) (verschärft am 03.12.2026, vorher drei); Fall (B) braucht nur Links-Distributivität und \(u\otimes g=g\otimes u\) statt voller Kommutativität | bewiesen (03.12.2026, Lean) | Lean `Seitentreue`, `Trilogie` | 5 (noch nicht im Buch) |
| S47 | **Genau zwei Rechenwelten** als ein Satz: Wert- und Gestaltwelt tragen je eine gesetzestreue Arithmetik, keine Mischung aus Wert, Gestalt und Bruch tut es, der Bruch hat keine Addition; jede Trageeigenschaft ist für sich erfüllbar, die Unmöglichkeitssätze sind also nicht leer | bewiesen (03.12.2026, Lean `exactly_two_worlds`, `nonvacuous`) | Lean `Koordinaten` | 5 |
| S48 | **Allgemeine Basisfolgen** (Arbeitsdokument `basen.md`): Gestalt-⊕-Mischfälle scheitern für jede Basisfolge an zwei Instanzen; Wert-⊕ mit Gestalt-⊗ ist genau dann distributiv, wenn \((b_j)_{j\ge2}\) konstant ist; bei \(b_j\to\infty\) ist kein gemischtes System distributiv; ein gradtreues Gestaltprodukt gibt es bei unbeschränktem \(b\) genau dann, wenn \(b_n=\alpha+q\,b_{n-1}\) (affine Rekursion; ohne Gradbedingung offen, Korrektur 03.12.2026); genau zwei Rechenwelten genau dann, wenn \(b\) unbeschränkt und affin-rekursiv ist (unter derselben Gradbedingung) | Punkt 1 (Gestalt-⊕-Mischfälle, kein Bruch-⊕, Eindeutigkeit für jedes \(b\)) bewiesen, Lean `Basen.lean` (03.12.2026); Rest Skizze (Papierbeweise Fable, Experimente an zehn Familien stimmen überein) | `basen.md` | – |
| S49 | **Horizonte sind Normkugeln in \(\omega^\omega\)** (`einbettung.md` E1): Gestalt ↔ Ordinalzahl \(\sum\omega^d c_d\); in jedem Horizont ist die Wertordnung die Gestaltordnung und der Wert die Zählfunktion \(V_n(c)=\#\{c'\in H_n: c'<_\omega c\}\), für jede Basisfolge; bei monotonem \(b\) ist \(Z\) die Inklusion (Limes \(\omega^\omega\)), \(L\) erhält den Rang (Limes \(\omega\)) | Teile 1, 2, 4 und Wohlordnung/Einbettung in \(\omega^\omega\) in Lean (`Ordnung.lean`), Typ genau \(\omega^\omega\) Standard, horizontübergreifender Teil 5 Papier (03.12.2026) | `einbettung.md` | – |
| S50 | **Hori-Goodstein-Folgen** (E2): Gestalt festhalten, Horizont +1, Wert −1; für monotones \(b\) endet jede Folge; Längenrekursion \(F_d(n)=F_{d-1}^{\,b_{n+2-d}}(n)\), geschlossene Formeln bis Grad 2; gleiche Hardy-Stufe wie die klassische schwache Goodstein-Folge, Stufensprung bei exponentiellen Basen | Termination und Längenrekursion in Lean (`goodstein`, `goodsteinLength_unit`, `goodsteinLength_eq_iterGF`; 03.12.2026); Hardy-Einordnung und Stufensprung Papier | `einbettung.md`, `daten/einbettung/` | – |
| S51 | **Gestalt-Halbring und Burnside-Bild von \(S_\infty\)** (E3, nach Harman–Snowden): Gestalt ↔ \(\bigsqcup c_d\,\Omega^{[d]}\) (transitiv, \(\Omega^{[d]}=S/S(d)\)), Gestaltprodukt = Bahnzerlegung des Produkts (S3), Wert = Maß \(\mu_{n+1}\), führende Null = \(\mu_t\to\mu_{t+1}\); die Horizonte haben dort kein Gegenstück | Übersetzung (03.12.2026) | `einbettung.md` | – |
| S52 | **q-Produktformel** (E4): für \(b_n=\alpha+q\,b_{n-1}\) ist \(W_n(d)W_n(e)=\sum_k\alpha^k q^{(d-k)(e-k)}\binom dk_q\binom ek_q[k]_q!\,W_n(d+e-k)\); Umkehrung elementar für gradtreue Produkte (\(X\cdot X\) als Kombination vom Grad ≤ 2 erzwingt die Rekursion), ohne Gradbedingung offen; für \(b_j=[j+1]_q\) zählt \(W_n(d)\) partielle Fahnen in \(\mathbb F_q^{n+1}\) | bewiesen und gerechnet (03.12.2026); vermutlich Elliott 2014, Thm. 1.5/1.6, in anderer Normierung | `einbettung.md` | – |
| S53 | **Ackermann-Wachstum der Hori-Goodstein-Folgen:** im Fakultätssystem \(A(d,k)+d\le F_d(k+d)<A(3d+1,k+d)\) (untere Schranke für jede Basisfolge mit \(b_j\ge j+1\)); jedes \(F_d\) ist primitiv-rekursiv, die Länge entlang der Diagonale (Start \((2n+2)^{\underline n}\) im Horizont \(2n+1\)) übersteigt schließlich jede primitiv-rekursive Funktion; mit Parsons folgt: \(I\Sigma_1\) beweist nicht, dass alle Hori-Goodstein-Folgen des Fakultätssystems enden (dieser Schritt nicht formalisiert) | bewiesen, Lean `GoodsteinWachstum.lean`, `GoodsteinSchranke.lean`, `GoodsteinSatz.lean` (03.12.2026) | `einbettung.md` E2 | – |
| S54 | **Schwelle der Goodstein-Längen:** Falle im festen Horizont (\(n+V_H(c)\le H\) ⇒ Länge ≤ \(V_H(c)\)); für \(b_j=\lfloor\log_2 j\rfloor+2\) ist jede Länge ab Horizont \(n\) kleiner als \(2^{4(n+1)^2}\); im Fakultätssystem gibt es keine primitiv-rekursive Schranke. Unbeschränkte Basen genügen also nicht | bewiesen, Lean `GoodsteinSchwelle.lean` (04.12.2026; Idee des Gegenbeispiels: GPT) | `goodstein.md` | – |
| S55 | **Endhorizont = Hardy-Hierarchie** zu den Fundamentalfolgen \((\alpha+\omega^{d+1})[n]=\alpha+\omega^d\cdot b_{n+1-d}\), mit Eindeutigkeit | bewiesen, Lean `GoodsteinHardy.lean` (04.12.2026) | `goodstein.md` | – |
| S56 | **Erbliche Norm bis \(\varepsilon_0\):** \(\sigma(\sum\omega^{\alpha_i}c_i)=\max(\sigma(\alpha_i)+c_i)\); Kugeln endlich (Größen 1, 2, 6, 192, Produktformel), erbliche Goodstein-Folgen enden, das alte System ist eingebettet (Norm und Ordnung) | bewiesen, Lean `Erblich.lean` (04.12.2026; Norm vorgeschlagen von GPT) | `goodstein.md` | – |
| S57 | **Phasenübergang:** Fallenkriterium (zu jedem \(n\) primitiv-rekursiv ein \(H\) mit \(b_H^n+n\le H\) ⇒ Längen primitiv-rekursiv beschränkt); polynomiale Basen (\(b_j^p\ge j\)) geben Ackermann-artige Längen ohne primitiv-rekursive Schranke, Beispiel \(\lfloor\sqrt j\rfloor+2\); genaue Äquivalenz über \(J_p\) = größtes \(J\) mit \(b_j^p\ge j\) für alle \(j\le J\) | Kriterium und polynomiale Basen in Lean (`GoodsteinPolynom.lean`, 04.12.2026); Äquivalenz über \(J_p\) Papierbeweis, begutachtet (trägt); Kern bekannt (Kojman–Omri, Omri–Weiermann) | `goodstein.md` | – |
| S58 | **PA-Unabhängigkeit der erblichen Fassung:** die Längen liegen zwischen Stufen der Wainer-Hierarchie, die Diagonale über \(F_{\varepsilon_0}(\lfloor\sqrt n\rfloor-2)\); PA beweist nicht, dass alle erblichen Hori-Goodstein-Folgen enden | Papierbeweis (Fable, 04.12.2026), begutachtet, Korrekturen eingearbeitet (ein Monotonie-Lemma, zwei kleine Lücken); vollständig bis auf zwei zitierte Standardsätze (Klassifikationssatz für PA, an der Quelle geprüft; Monotonie der Wainer-Funktionen); nicht formalisiert | `goodstein.md` | – |

## Vermutungen

Details in `conjectures.md`.

| ID | Aussage | Status |
|---|---|---|
| V1 | \(\delta_{\mathrm{hor}}\in\{-1,0,+1\}\) | **widerlegt** (G7: \((9,720)\)) |
| V1′ | \(\delta_{\mathrm{hor}}\ge-1\) | **widerlegt** (G9: \(-2\) ab Schale 15, \(-3\) ab \(\approx100\)) |
| V1″ | \(\delta_{\mathrm{hor}}\) nach oben unbeschränkt | vermutet (\(+2/+3/+4\) ab \(n=9/14/20\)) |
| V1⁗ | Tiefengesetz: \(\min_{\text{Schale }m}\delta=-g(m)\), Schalenlücke \(g(m)\to\infty\) invers-fakultätisch langsam | vermutet, bestätigt bis \(m=200\) |
| V2 | Formel/Asymptotik für \(\beta(r,r)\) | offen |
| V3 | kombinatorische Beschreibung von \(D(n)\) | **im Kern gelöst** (S23); Ein-Ziffern-Fälle vollständig (S37); Rest: allgemeine Ziffernstatistik von \(n!\) |
| V4 | Starrheit: strenge Gesetze erzwingen \(\rho_\times=\mu\) | **widerlegt** (G8: Exzess-Halbringe) |
| V4′ | Klassifikation der gekoppelten (Nicht-Produkt-)Arithmetiken | offen, **Leitfrage** |
| V5 | Formel für \(F(n)\) (folgt aus V3) | offen |
| V6 | handliche obere Schranke für \(\beta\) | offen |
| V8 | Existiert eine Arithmetik, für die \(K_S\) Homomorphismus ist? | **beantwortet: ja** (Satz S16, Dualitätssatz) |
| V9 | Seitentreue: gesetzestreue Arithmetiken mischen Wert- und Strukturseite nie | **BEWIESEN** als Satz S18 (Anhang E); V9′ negativ beantwortet |
| V10 | Nichtkommutativer Mischfall B | **beantwortet: NEIN** unter Halbring-Axiomen (Satz S31); nur einseitig-distributive Kuriosität außerhalb der Axiomatik denkbar |
| V10′ | Einseitig (nur links) distributiver, nichtkommutativer Mischfall B: erfüllbar? | offen (03.12.2026: die Links-Kette ist widerspruchsfrei, eine Konstruktion fehlt) |
| V11 | Interchange-Defekt: \(\Omega(h)\ge0\) | **BEWIESEN** als Satz S27 (Anhang F.8) |
| V12 | Dreiseitige Seitentreue (Wert/Gestalt/Bruch) | **BEWIESEN** (S29 + S30, Anhang G.4/G.5) — die Seitentreue ist eine Trilogie |
| V13 | Entspricht \(\sigma\) unter der Inversionsfolgen-Bijektion einer klassischen Permutationsstatistik? | **beantwortet: ja, einer einfachen** (03.12.2026): \(\sigma(\pi)=\max(0,\,n-f(\pi))\), \(f\) = Länge des Fixpunkt-Präfixes von \(\pi\in S_{n+1}\). Skizze: \(Z\) (führende Null) entspricht \(\pi\mapsto 1\oplus\pi\), mit S4 ist \(\{\sigma\le r\}=Z^{n-r}(H_r)\). Exhaustiv bis \(S_8\); Lean steht aus |
| V14 | Die Wert-⊕-Mischfälle (S18 A, S29) haben keine endlichen Zeugen: jede endliche Menge von Distributivitätsinstanzen ist erfüllbar | vermutet (03.12.2026, Fable-Review; Gegenstück zu S46) |
| V15′ | Wert-⊕ mit Bruch-⊗ distributiv erfüllbar genau dann, wenn eine zugleich wert- und bruchgetragene Multiplikation existiert (vermutlich nur bei im Wesentlichen konstanter Basis; im Dezimalsystem leistet das \(\otimes=(n+m,\,xy)\)) | offen (03.12.2026, `basen.md`) |
| V16 | Länge der Hori-Goodstein-Folge als Hardy-Funktion: ist die Hardy-Funktion zu \(\lambda[h]=\beta+\omega^{d-1}(h+1-d)\); offen nur die Einordnung ins Schema von BCW bzw. Fernández-Duque–Weiermann (Thm. 7.12) | großteils beantwortet (03.12.2026, `einbettung.md` E2) |
| V17 | Stufensprung und Schwelle: Wie schnell müssen die Basen wachsen, damit die Goodstein-Längen nicht mehr primitiv-rekursiv beschränkt sind? | im Grundsatz beantwortet (04.12.2026): S54 in Lean, S57 als Papierbeweis; offen ist die genaue Stufe bei polynomialen Basen |
| V18 | q-Gegenstück zu S51: Das Produkt zerfällt auf G-Mengen nicht in Fahnenbahnen; gilt die Formel in \(\Theta(GL_\infty(\mathbb F_q))\) oder mit den Bahnen \(\mathrm{Inj}(\mathbb F_q^d,-)\)? | offen (03.12.2026) |

## Gegenbeispiele

Details in `counterexamples.md`: G1–G6.

## Verworfene Richtungen

Details in `verworfen.md`: X1–X9. Verworfen heißt begründet beiseitegelegt,
nicht vergessen — Kandidaten für das Buchkapitel „Sackgassen".
