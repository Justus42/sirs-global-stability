# Allmählich nachlassender Schutz: Herleitungen

1.1.2027, Claude Opus 5.6 (KI). Status **behauptet**, von keiner anderen Sitzung gelesen, kein Lean. Kurzfassung: `BERICHT.md`. [Q] = `../schutzverlauf-klasse/SATZ.md`, dort Modell (1), (∗), Bedingung (8) und Vermutung B.

## 1. Modell und Abgrenzung

Nach jeder Ansteckung hat ein Mensch eine nicht fallende Empfänglichkeit γ(a) ∈ [0,1], a = Zeit seit der Ansteckung. F ist die Ansteckungskraft, S die mittlere Empfänglichkeit, J = SF, F = λ̄∗J, R0 = ∫λ̄ > 1. Jede Ansteckung setzt a auf 0. Ansteckend ist nur, wer voll geschützt ist (γ = 0). **Ganz-oder-gar-nicht** heißt γ ∈ {0,1}. Dann ist S = 1 − P∗J, und nur die mittlere Schutzkurve zählt. Nimmt γ Zwischenwerte an, reicht die mittlere Kurve nicht: Wer halb geschützt ist, kann sich anstecken und fängt von vorn an, und wie viele das sind, hängt von F ab.

**Stufen.** Zustände k = 0..m mit Empfänglichkeit σ_k, σ_0 = 0, σ_m = 1, Übergang k → k+1 mit Rate r_k, n = Anteile: n' = A n − F·diag(σ)n + J e_0, J = F·Σσ_kn_k. Bei gegebenem F ist das linear.

Wie in [Q] genügt für das Einpendeln bei **jedem** λ̄ und R0 > 1 die Ungleichung

```
(∗)   ⟨ln S⟩ ≥ ln ρ ,   ρ = ⟨J⟩/⟨F⟩ ,      Gleichheit nur für konstantes S,
```

dazu lokale Stabilität und Kompaktheit. Dass der Übertragungsschritt aus [Q] hier wörtlich gilt, habe ich nur durchgesehen, nicht ausgeführt.

## 2. Ein Zustand ohne vollen Schutz (vollständig)

Zustände: teilweise empfänglich (σ < 1, Rate δ), dann voll empfänglich. Mit p = Anteil der ersten ist S = 1 − (1−σ)p und p' = F(1−p) − δp, also

```
S' = −F(S−σ) + δ(1−S) .
```

**Satz 1.** *Dann gilt (∗).* Auf Grenzverläufen ist S > σ gleichmäßig. Aus ⟨J⟩ = ⟨SF⟩ folgt ρ > σ und ⟨F(S−ρ)⟩ = 0. Mit φ(S) = (S−ρ)/(S−σ) ist 0 = ⟨φ(S)S'⟩ = −⟨F(S−ρ)⟩ + δ⟨(1−S)φ(S)⟩, also ⟨(1−S)(S−ρ)/(S−σ)⟩ = 0. Für σ < S ≤ 1 gilt

```
(1−S)(S−ρ)/(S−σ) ≤ C ln(S/ρ) ,    C = ρ(1−ρ)/(ρ−σ) :
```

Die Ableitung von rechts minus links ist (S−ρ)·q(S) / (S(S−σ)²(ρ−σ)) mit q(S) = (ρ−σ)S² + (ρ−3ρσ+2σ²)S − (1−ρ)σ². q hat positiven Leitkoeffizienten, q(0) ≤ 0 und q(σ) = σ(1−σ)(ρ−σ) ≥ 0, also q > 0 für S > σ. Die Differenz hat daher ihr Minimum 0 bei S = ρ. Mittelwerte geben (∗). ∎ (`local_proof.py` prüft die Ableitung symbolisch.)

Das ist der Grenzfall c → ∞ von Abschnitt 4. Wörtlich genommen müsste man sich dort schon während der Ansteckung neu anstecken können.

## 3. Kleine Störungen

Für festes F sei v = g(z)·u die relative Antwort der Neuansteckungen J auf eine relative Störung u von F. Im Gleichgewicht lautet die charakteristische Gleichung g(z)·λ̄̂(z)/R0 = 1. Bei festem F ist die Kette ein Markow-Prozess, g also analytisch für Re z ≥ 0, und g → 1 für z → ∞. Ist |g(iω)| ≤ 1 für alle ω, folgt |g| ≤ 1 für Re z ≥ 0. Weil |λ̄̂(z)| < R0 für alle z ≠ 0 mit Re z ≥ 0 ist (λ̄ ist eine Dichte), gibt es dann keine Nullstelle mit Re z ≥ 0, auch nicht bei 0, denn |g(0)| < 1. Das ist (8) in [Q].

**Satz 2.** *(i) Kette c, δ mit Empfänglichkeiten 0, σ, 1: |g(iω)| ≤ 1 für alle c, δ, F > 0, ω und jedes σ ∈ (0,1). (ii) Kette a, b, d mit 0, 0, σ, 1: dasselbe für σ ≥ d/(a+b+d).*

*Beweis.* g = N/D mit Polynomen in z. `local_proof.py` rechnet |D(iω)|² − |N(iω)|² exakt aus. Nach Multiplikation mit einem positiven Nenner ist es ein Polynom in den Raten, F, ω² und e, mit σ = e/(1+e) in (i) und σ = (d+e)/(a+b+d+e), e ≥ 0, in (ii). **Alle 64 bzw. 685 Koeffizienten sind ≥ 0.** ∎

Von Hand für (i): Mit k = 1−σ, D = δ+σF, E = F²kσ/D ist der Koeffizient von ω² gleich F²(1−2kσ) + 2cFσ − E² ≥ F²σ² + 2cFσ, weil E ≤ kF und 1 − 2kσ − k² = σ² ist. Das konstante Glied ist ≥ 0, weil F(D+kc) ≥ cE ist.

**Satz 3 (kleines F).** *Sei w(a) = 1 − E γ(a) die mittlere Schutzkurve, integrierbar. Ist Re ŵ(iω) < 0 für ein ω, ist |g(iω)| > 1 für alle kleinen F.* In den Bezeichnungen von [Q] 7 ist |g| = F|K̂|/|Ĝ|, und partielle Integration gibt Ĝ(iω) = 1/(iω) + F/ω² + F·ŵ(iω)/(iω) + o(F) und F·K̂(iω) = 1/(iω) + F/ω² + o(F). Also |Ĝ|² − |FK̂|² = 2F·Re ŵ(iω)/ω² + o(F).

*Daraus Instabilität (Skizze, wie [Q] Satz 3):* Für z0 = ε + iω mit kleinem ε ist ζ0 = 1/g(z0) im offenen Einheitskreis. Die Zahlen e^{−z0·s}, 0 ≤ s ≤ 2π/ω, umlaufen ihn fast, und Mischungen davon treffen jeden inneren Punkt. Also gibt es eine beschränkte Dichte mit beschränktem Träger und λ̄̂(z0)/R0 = ζ0. Zulässig ist sie, wenn zu jeder Zeit noch jemand voll geschützt ist. R0 ergibt sich aus F und geht für F → 0 gegen 1.

**Folgerung 4.** *Die Grenze in Satz 2 (ii) ist genau.* Dort ist Re ŵ(iω) ein positives Vielfaches von (a+b) + (1−σ)(abd − ω²(a+b+d))/(d²+ω²). Für ω → ∞ geht das gegen a+b − (1−σ)(a+b+d), und das ist negativ genau für σ < d/(a+b+d). Für σ = 0 sind es drei volle Stufen, dort ist die Instabilität im Repo bekannt.

**Folgerung 5 (Vermutung B scheitert an kleinen Störungen).** Voller Schutz Exp(c), danach γ(a) = min(a, 1) bei allen. Die Schutzphase hat konstantes Risiko, γ ist konkav, die Voraussetzungen von Vermutung B sind also erfüllt. Es ist

```
Re ŵ(iω) = c·[ c(1−cos ω) + ω sin ω ] / ( ω²(c²+ω²) ) .
```

Für ω = 2π − η mit kleinem η > 0 ist die Klammer cη²/2 − 2πη + O(η²) < 0, **für jedes c**. Satz 3 gibt die Instabilität des Gleichgewichts. Dass auch ein erlaubter Start nicht einläuft, ist damit nicht gezeigt, aber zu erwarten. Wie stark: Bei c = 1, F = 0,3, ω = 4,53 ist |g| − 1 ≈ 0,0013 (`linear_counterexample.py`), die Ansteckungskraft müsste also fast vollkommen im Takt liegen.

*Allgemein:* Steigt γ nach der Schutzphase konkav mit Dichte γ', ist Re ŵ ≥ 0 für alle c genau dann, wenn ∫γ'(a)cos(ωa)da ≥ 0 ist für alle ω. Hinreichend ist γ' fallend **und konvex**. Konkav allein heißt nur fallend. Eine berichtigte Vermutung wäre also: γ' fallend und konvex. Das deckt 1 − e^{−a} und a/(1+a) ab. Für größere F ist das nur an Beispielen gerechnet (`results/local.txt`).

*Zweite volle Phase und exponentielles Nachlassen:* Für γ = 1 − e^{−da} nach zwei Phasen mit Raten a, b ist ŵ dieselbe wie bei drei vollen Stufen. Dann ist Re ŵ < 0 für große ω, und die Stabilität für jeden Ansteckungsverlauf geht immer verloren.

## 4. Jeder Start: der Kandidat

Zustände: z voll geschützt (Rate c), p teilweise (σ, Rate δ), x voll empfänglich, x+p+z = 1, S = x + σp. Bei kurzem starkem F laufen x und p wie x' = −Fx, p' = −σFp, also bleibt q = ln x − (ln p)/σ dabei konstant. Setze

```
H = x + p − ρ ln x + K(q) ,      H' = −F(S−ρ) + L + K'(q)·M ,
L = cz − ρδp/x ,      M = δp/x + δ/σ − cz/(σp) .
```

F kommt nur noch in −F(S−ρ) vor, und dessen Mittelwert ist 0. Also ⟨L + K'(q)M⟩ = 0, und (∗) folgt, sobald es **eine Funktion κ = K' von q allein** gibt mit

```
(U)   L + κ(q)·M ≤ C·ln(S/ρ)     für alle x, p > 0 mit x + p ≤ 1 .
```

C ist durch das Gleichgewicht festgelegt (Gradientenvergleich). Für jedes q verlangt (U) nur, dass die größte untere Schranke für κ nicht über der kleinsten oberen liegt. Das ist die Bauform von Lemma 1 in `../schutzverlauf-sirs/SATZ.md`.

**Gerechnet** (`certificate.py`): In 340 zufälligen Fällen (σ von 0,005 bis 0,995, c/δ von 10⁻³ bis 10³, ρ fast von 0 bis 1) war das Intervall für jedes geprüfte q nicht leer. Nahe am Gleichgewicht wächst seine Länge wie das Quadrat des Abstands, mit positivem Faktor (4 Fälle). In den knappsten Fällen ist der relative Abstand nur etwa 10⁻⁷. **Gegenprobe** (`control.py`): Mit σ = 3 auf dem Ast, auf dem S mit F wächst, kann (∗) nicht gelten, und (U) wird dort verletzt gefunden.

**Was zum Beweis fehlt:**
1. (U) selbst. M wechselt entlang einer Kurve bis zu zweimal das Vorzeichen, und die Schranken werden je nach Fall am Rand z = 0 oder im Innern angenommen (`structure.py`). Der Beweis von Lemma 1 überträgt sich also nicht wörtlich.
2. Messbarkeit und Beschränktheit von κ, damit K zulässig ist, und der Fall der Gleichheit.
3. Der Übertragungsschritt aus [Q] (Kompaktheit, Netz) für dieses Modell.

**Mehr Stufen.** Mit m Stufen hängt K von m−1 Größen ab, schon bei zwei teilweisen Stufen ist (U) also keine Aufgabe je Kurve mehr. Für die Kette aus Satz 2 (ii) ist (∗) offen.

## 5. Rechnungen

`sh run_all.sh`, rund 10 Minuten auf einem Kern. Alles außer `local_proof.py` ist Gleitkomma, also Hinweis und kein Beleg. Alle Programme stammen vom Verfasser.

| Programm | Frage | Ergebnis |
|---|---|---|
| `local_proof.py` | Satz 1 (Ableitung), Satz 2 | exakt, keine negativen Koeffizienten |
| `local.py` | (8) für feste Kurven γ nach Schutzphase Exp(c) | 1−e^{−a}, a/(1+a), gekappte Wurzel: hält. min(a,1): verletzt für c = 5, 1, 0,2. Zwei Geraden (konkav, steil dann flach): für eine von zwei verletzt. Die beiden Kontrollen (anfangs konvex) verletzt für jedes endliche c |
| `chain_local.py` | Ketten mit ein oder zwei teilweisen Stufen | eine: 300 Fälle, nie verletzt. Zwei, beliebige Raten: 6 von 1500 verletzt, alle mit kleiner erster Empfänglichkeit (Ausgabe nicht abgelegt) |
| `four_states.py` | Grenze d/(a+b+d) | an der Grenze 40 von 40 stabil, 30 Prozent darunter 40 von 40 instabil |
| `certificate.py`, `control.py`, `structure.py` | (U) | Abschnitt 4 |
| `star_chain.py` | direkte Suche nach Verletzungen von (∗) mit periodischem F | drei volle Stufen (Kontrolle): gefunden. Eine teilweise Stufe, 7 Fälle: keine. Exponentielles Nachlassen in 4 oder 8 Schritten: keine. **Schwach:** Bei vier Zuständen unterhalb der Grenze, wo nach Folgerung 4 kleine Verletzungen existieren, fand die Suche keine (`results/four_states.txt`) |
| `realistic.py` | konstante Ansteckungskraft, gleiche mittlere Kurve, plötzlich gegen allmählich | `BERICHT.md`. Es gibt Fenster: Bei T = 50, R0 = 2 ist allmählich Form 4 und 5 instabil, 6 bis 16 stabil, 20 wieder instabil (mit feinerem Frequenzraster bestätigt). Verglichen ist daher jeweils die kleinste instabile Form |

## 6. Schwache Stellen

1. Die Instabilität in Abschnitt 3 ist eine Skizze und betrifft nur die Linearisierung.
2. Satz 2 hängt an der Herleitung von g im Programm. `chain_local.py` rechnet g getrennt mit Matrizen aus, stammt aber vom selben Verfasser.
3. Neuheit nicht belegt, siehe `BERICHT.md`. Für konstante Ansteckungskraft könnte Thieme und Yang 2002 den Teilfall enthalten.
