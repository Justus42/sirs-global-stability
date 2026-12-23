# Vermutung 15 mit Impfung, eine Stadt

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweis von Hand, nicht in Lean. Ein Prüfer aus einer anderen Sitzung hat Abschnitte 1 bis 4 gelesen
und keinen Fehler gefunden (Pull Request 74, `pruefungen/pr-073.md`, Stand `d674317`). Danach sind seine Textpunkte eingearbeitet, diese Änderungen hat er nicht gelesen. Kein Mathematiker hat das gelesen.
Neuheit ist **nicht** gesichert (Abschnitt 7). Rechnungen in Gleitkomma sind Hinweise, keine Belege.

## 1. Antwort

Gefragt war Vermutung 15 aus Ottaviano, Sensi, Sottile, arXiv 2109.05122: Läuft in ihrem Modell mit Impfung bei R0 > 1 jeder Verlauf mit Infizierten in das eine Gleichgewicht?

**Nicht entschieden, aber ein neuer Teil in beiden Lücken.** Sei q der Anteil des zweiten Stadiums an den Ansteckungen im Gleichgewicht.

| Bereich (eine Stadt) | Ergebnis |
|---|---|
| **Jede** Impfrate und **alle** übrigen Raten mit α, δ, γ + μ, β_A > 0, q unter einer Schranke, die nur von den Raten abhängt und immer positiv ist | **Ja** (Satz, Abschnitt 3) |
| Lücke 1 (ν > κ ≠ γ) und Lücke 2 (κ > γ mit δ(κ − ν) ≥ (γ − ν)(α + κ − ν)), q über der Schranke | Hier **offen**. Numerisch passt eine Funktion in allen 1.943 Fällen, eine Formel für ihre Gewichte fehlt (Abschnitt 5). **Nachtrag:** Lücke 2 und in Lücke 1 der Fall κ > γ sind inzwischen behauptet, der Rest zum Teil. Aktueller Stand: `verallgemeinerung/vermutung-15-schwelle/STAND.md` |
| Gegenbeispiel | Keines gefunden (Abschnitt 6) |

Bei ausgewürfelten Raten lag die Schranke in der Hälfte der Fälle über 0,70, in 5 % unter 0,28 (`results/theorem.txt`). Sie liegt nie über 1/√2. Steckt nur das zweite Stadium an (q = 1), sagt der Satz nichts.

**Vorsicht mit Theorem 14 der Arbeit** (β_A < δ_I): Das allgemeine Kriterium, auf das sich sein Beweis stützt, ist so, wie es dort steht, falsch (Abschnitt 4). Das Theorem ist dadurch
nicht widerlegt, aber die Lücken sollten nicht auf β_A ≥ δ_I eingeschränkt werden, bevor das geklärt ist.

## 2. Modell, am Original abgeglichen

Gleichung (1) der Arbeit, eine Gruppe, aus dem TeX-Quelltext gelesen, in unseren Buchstaben:

```
S' = μ − (β_A A + β_I I) S − (μ + ν) S + δ R
A' = (β_A A + β_I I) S − (α + κ + μ) A
I' = α A − (γ + μ) I
R' = κ A + γ I + ν S − (δ + μ) R            S + A + I + R = 1
```

Übersetzung: ihr γ ist unser δ (Immunitätsverlust), ihr δ_A unser κ, ihr δ_I unser γ. Wortlaut: „The endemic equilibrium x* is globally asymptotically stable in Γ̄° for system (1) if R0 > 1.“
Weitere Voraussetzungen nennt die Vermutung nicht.
Dort, Formel (5): R0 = (β_A + αβ_I/(γ + μ)) · (μ + δ)/((α + κ + μ)(μ + ν + δ)).

Kurz: x, a, y für S, A, I. **A = μ + ν + δ**, r = α + κ + μ, g = γ + μ (A bezeichnet ab hier diese Rate). Mit R = 1 − x − a − y:

```
x' = (μ + δ) − A x − δ(a + y) − J,    a' = J − r a,    y' = αa − g y,    J = x(β_A a + β_I y)
```

Voraussetzungen: α, δ, g, β_A > 0, die übrigen Raten ≥ 0, R0 > 1. `*` bezeichnet das Gleichgewicht, es ist eindeutig und positiv (dort bewiesen, ebenso in PR 56). Dort ist y* = αa*/g, also

**q = β_I y*/(β_A a* + β_I y*) = α β_I/(g β_A + α β_I).**

## 3. Satz

Für reelles ω sei H(iω) = [iω + r + δ + δα/(iω + g)]/(iω + A) und L(ω) = g²/(ω² + g²).

**Satz.** Es gebe ein t > 0, sodass für alle ω ∈ [0, ∞], auch im Grenzwert ω → ∞,

```
(F)    Re H(iω)  >  q · [ t|H(iω)|²/2 + (1 + L(ω))/(2t) ].
```

Dann läuft jeder Verlauf mit a(0) > 0 in das Gleichgewicht, und dieses ist stabil. Bei β_I > 0 genügt a(0) + y(0) > 0.

**Folgerung.** (F) gilt jedenfalls, wenn q < q0 mit

```
q0 = min(1, (A(r + δ) − δα)/A²) / ( √2 · [ max(1, (r + δ)/A) + δα/(gA) ] )  >  0.
```

Zu beliebigen Raten α, κ, γ, δ, μ, ν und beliebigem β_A gilt die Vermutung also für alle genügend kleinen β_I, soweit dabei R0 > 1 ist, und bei β_I = 0 ohne weitere Bedingung.
Reicht β_A allein nicht für R0 > 1, kann die Aussage leer sein.

### Beweis der Folgerung

Der Zähler von Re H(iω) nach Erweitern mit A − iω, Nenner A² + ω²:

A(r + δ) + ω² + δα(Ag − ω²)/(g² + ω²) ≥ A(r + δ) − δα + ω².

Wegen A ≥ δ und r ≥ α ist A(r + δ) − δα ≥ Aδ > 0. Also Re H ≥ m := min(1, (A(r + δ) − δα)/A²) > 0. Ferner |H| ≤ h := max(1, (r + δ)/A) + δα/(gA).
Mit L ≤ 1 und t = √2/h ist die eckige Klammer in (F) höchstens t h²/2 + 1/t = √2 h. ∎

### Beweis des Satzes

**Schritt 1, Grundfunktion.** s = x/x*, e = a/a*, v = y/y*, σ = s − 1, ε = e − 1, v̂ = v − 1, ρ = v/e, B = r a*, G(w) = w − w* − w* ln(w/w*). Sei V₀ = G(a) + (qB/(αa*)) G(y).
Mit J = B s((1 − q)e + qv) und αa* = g y*:

V₀'/B = (1 − 1/e)(s((1 − q)e + qv) − e) + q(1 − 1/v)(e − v) = σε + q·W,   W = σε(ρ − 1) − (ρ − 1)²/ρ.

(Der Teil mit q = 1 ist sv − e − sρ + 1 + e − v − 1/ρ + 1 = σv − sρ + 2 − 1/ρ. Zieht man σε ab, bleibt W.)

**Schritt 2, Lemma: W ≤ max(|σε|, |σv̂|) für s ≥ 0, e, v > 0.** Sei d = ρ − 1 > −1. Dann ist W = σεd − d²/(1 + d) und d = (v̂ − ε)/e. Ist σεd ≤ 0, so ist W ≤ 0. Sonst drei Fälle:

- d < 0: Dann ist |d| < 1, also W ≤ |σε|.
- d > 0, σ > 0, ε > 0: 0 < ε/e < 1 und v̂ > ε, also W ≤ σ(v̂ − ε)ε/e ≤ σv̂.
- d > 0, σ < 0, ε < 0: p = σε liegt in (0, 1), weil σ ≥ −1 und ε > −1. Das Maximum von pd − d²/(1 + d) über d > −1 liegt bei 1 + d = 1/√(1 − p) und beträgt (1 − √(1 − p))² ≤ p.

Für jedes T > 0 folgt W ≤ Tσ²/2 + (ε² + v̂²)/(2T), also

(1)   V₀'/B ≤ Φ := σε + q[ Tσ²/2 + (ε² + v̂²)/(2T) ].

**Schritt 3, der lineare Rest.** Sei u = x + a, û = u − u*, â = a − a*, ŷ = y − y*. J hebt sich in u' weg, deshalb ist **exakt**

(2)   û' = −A û + (A − r − δ) â − δ ŷ,    ŷ' = α â − g ŷ.

Φ ist eine quadratische Form in (û, ŷ, â), denn σ = (û − â)/x*, ε = â/a*, v̂ = ŷ/y*. Aus (2) mit Eingang â: Übertragungsfunktion nach x̂ = û − â ist −H, nach v̂ ist sie g/(λ + g) · 1/a*.
Setzt man â = 1 bei Frequenz ω ein, wird Φ mit T = t x*/a* zu

(1/(x*a*)) · { −Re H + q[ t|H|²/2 + (1 + L)/(2t) ] },

und das ist nach (F) negativ, auch für ω → ∞.

**Schritt 4, Frequenzsatz.** (2) ist stabil (Eigenwerte −A, −g). Nach dem Lemma von Kalman, Yakubovich und Popov in der strikten Fassung (Rantzer 1996, hier nach Lidström und Rantzer, arXiv 1510.00070, Lemma 1; gilt bei stabiler Matrix ohne Steuerbarkeit)
gibt es eine symmetrische Matrix P und c > 0 mit

d/dt (ζᵀPζ) + BΦ ≤ −c(û² + ŷ² + â²)  längs (2),  ζ = (û, ŷ).

Für â = 0 ist Φ = q[Tû²/(2x*²) + ŷ²/(2Ty*²)] ≥ 0. Also ist ζᵀPζ längs der stabilen Gleichung ζ' = Mζ streng fallend, und P ist positiv definit.

**Schritt 5, Schluss.** V = V₀ + ζᵀPζ erfüllt V' ≤ −c(û² + ŷ² + â²). V ≥ 0 verschwindet nur im Gleichgewicht und wächst bei a → 0 über alle Grenzen, bei q > 0 auch bei y → 0.
Für t > 0 sind a und y positiv: Ist a(0) > 0, so bleibt a wegen a' ≥ −ra positiv, und y wächst aus αa. Ist a(0) = 0 < y(0) und β_I > 0, so wird x sofort positiv und dann a.
Ab da ist V endlich, seine Subniveaumengen sind kompakt in {a > 0} (bei q > 0 auch in {y > 0}), und V fällt außerhalb des Gleichgewichts streng. ∎

(In Γ̄°, dem Inneren aus der Vermutung, ist a(0) > 0 immer erfüllt.)

**Nachgerechnet** (`theorem.py`): V' direkt aus dem Modell, P aus der Riccati-Gleichung, Zustände ab 10⁻⁸ und mit Bergsteigen gesucht. Kein Verstoß. Kontrolle: Dieselbe Funktion bei sechsfachem q
scheitert in rund der Hälfte der Fälle. Zwei Beispiele mit 180 Tagen Immunität, je Tag gerechnet:
Lücke 1 (α = 0,2; κ = 0,005; γ = 0,15; ν = 0,01) erlaubt q bis 0,36, Lücke 2 (α = κ = 0,2; γ = 0,05; ν = 0) nur bis 0,16. Lange Immunität ist also der schlechtere Fall.

## 4. Theorem 14 der Arbeit

Sein Beweis benutzt die Bedingung (H4), zitiert nach Lu und Lu 2017: Zur Matrix B(t) einer linearen Gleichung w' = B(t)w gibt es Funktionen c_ii(t) mit b_ii + Σ_{j≠i}|b_ij| ≤ c_ii
(bis auf feste Gewichte), deren Zeitmittel **je Zeile** negativ sind. Daraus soll folgen, dass w abklingt.

**Als allgemeine Aussage über lineare Gleichungen ist das falsch.** Gegenbeispiel mit Periode 2 und zwei Komponenten (`averages.py`): Zeit 0,01 mit [[−990, 1000], [0, −11]], Zeit 0,99 mit [[10, 0], [0, −11]],
dann dasselbe mit vertauschten Komponenten. Beide Zeilensummen haben Mittel −0,5, trotzdem wächst w je Periode um den Faktor 3,3 · 10⁸. Grund: Während eine Zeile positiv ist, übernimmt sie den Wert
der anderen. Man braucht das Mittel des **Maximums** der Zeilen.

In der Arbeit unterscheiden sich die Schranken h̄_1 bis h̄_4 durch verschiedene Summanden der Form S'/S, R'/R, A'/A, I'/I. Jeder hat Mittel null, das Maximum aber im Allgemeinen nicht.
Der Beweis hat damit eine Lücke (bestätigt in `pruefungen/pr-073.md`). **Nicht gezeigt** ist, dass Theorem 14 falsch ist, und auch nicht, dass sich die Lücke nicht anders schließen lässt. Lu und Lu 2017 lag nur im Zitat vor.
Betroffen wären auch Aussagen in PR 56, die sich für β_A < γ auf Theorem 14 berufen. Das muss eine andere Sitzung lesen.

## 5. Wo es hängt

Für q über der Schranke fehlt in V ein Term in x. Numerisch (Geburten in die übrigen Raten eingerechnet) passt

V = θ G(x) + G(a) + (qB/(αa*)) G(y) + quadratische Form in (x + a, z),   θ ∈ {0; 0,02; 0,1; 0,25; 0,5; 0,75; 1} je nach Raten,

gleichzeitig für q = 0 und q = 1 und damit für jedes q dazwischen (V' ist linear in q): 1.160 von 1.160 Ratensätzen mit Raten zwischen e⁻³ und e³, 783 von 783 zwischen e⁻⁵ und e⁵ (`ansatz_hints.py`).
Meist reicht θ = 0. Größeres θ braucht es vor allem, wenn die Immunität lange hält. Die Kontrolle mit falschem Vorzeichen wird in rund 90 % abgelehnt, nicht immer.

**Es fehlt:** eine Formel für θ und die drei Gewichte, für die sich V' ≤ 0 von Hand zeigen lässt. Explizite logarithmische Gewichte versagen nahe R0 = 1 (`versuche/vermutung-15.md`).

## 6. Gegenbeispiele

Das Gleichgewicht ist bei R0 > 1 immer stabil gegen kleine Störungen (Theorem 10 der Arbeit, PR 56). Ein Gegenbeispiel bräuchte also einen Wellenverlauf weit weg davon.
`counterexample_search.py` simuliert beide Lücken, die Hälfte der Ratensätze sind die am schwächsten gedämpften aus je 100, mit sechs Startpunkten, darunter fast keine Infizierten.
17.760 Verläufe zu 2.960 Ratensätzen, alle im Gleichgewicht. Kontrolle: Verliert man die Immunität in zwölf Stufen statt in einer, bleiben 132 von 312 Verläufen in Wellen.

## 7. Schwachstellen

- Neuheit: Die Literatursuche (PR 70) fand keine Lösung der Vermutung, schließt aber keine aus.
- Schritt 2 (Lemma, drei Fälle) und Schritt 4 (Zitat des Frequenzsatzes) sind die Stellen, die ein Prüfer zuerst lesen sollte. Die Fundstelle zum Frequenzsatz hat der Prüfer nachgelesen, das Original von 1996 nicht.
- Nur eine Stadt. Der Frequenzsatz liefert keine offensichtliche Übertragung auf Netze.
- Für ν ≤ κ ≤ γ und andere schon in PR 46 und PR 56 behandelte Raten ist der Satz schwächer als dort, weil er q beschränkt.
