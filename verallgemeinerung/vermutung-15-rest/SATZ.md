# Vermutung 15, eine Stadt: jeder Anteil des zweiten Stadiums

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweis von Hand, nicht in Lean. Ein Prüfer aus einer anderen Sitzung hat den Stand `87ddc29` gelesen und im Satz und Beweis
keinen Fehler gefunden (Urteil: `pruefungen/vermutung-15-rest.md`, eigener Pull Request). Danach sind seine Textpunkte eingearbeitet, diese Änderungen hat er nicht gelesen. Kein Mathematiker hat das gelesen. Neuheit ist **nicht** gesichert.
Rechnungen in Gleitkomma sind Hinweise, keine Belege. Modell, Bezeichnungen und Voraussetzungen: `verallgemeinerung/vermutung-15/SATZ.md`, Abschnitte 2 und 3.

## 1. Antwort

Gefragt war, ob Vermutung 15 (arXiv 2109.05122) auch gilt, wenn das zweite Stadium viel zur Ansteckung beiträgt. **Vollständig entschieden ist das nicht.** Neu ist ein Satz für jedes R0 > 1
und jede Aufteilung der Ansteckung auf β_A und β_I. Er stellt nur eine Bedingung (B) an die übrigen Raten.

| | Anteil der zufällig gezogenen Raten in der Lücke, den (B) abdeckt |
|---|---|
| Lücke 1 (ν > κ ≠ γ) | 22 % bei Raten zwischen e^−0,5 und e^0,5, 15 % bei e^±1, 8 % bei e^±2 |
| Lücke 2 (κ > γ mit δ(κ − ν) ≥ (γ − ν)(α + κ − ν)) | 94 %, 71 %, 43 % |

Die Prozente hängen von der Art des Ziehens ab. **(B) scheitert, sobald α + κ + μ + δ ≥ 4(μ + ν + δ)** (dann ist T ≥ 4),
also bei langer Immunität, wenn auch Impfung und Geburten langsam sind. Bei schneller Impfung kann (B) auch für beliebig lange Immunität gelten, etwa α = 1, κ = 0, γ = 1/4, ν = 1/2, μ = 0, δ → 0. Der Satz gilt auch für β_A = 0, also für Fälle von SEIRS mit Impfung, die nach der Lücke in Theorem 14 der Arbeit wieder offen sind.

## 2. Satz

Sei A = μ + ν + δ, r = α + κ + μ, g = γ + μ, mit α, δ, g > 0, alle übrigen Raten ≥ 0 (auch β_A = 0 ist erlaubt, anders als in der Vorarbeit), und

```
T = (α + κ + μ + δ + δα/g)/A,      G = 1 + (α + κ − ν)/g.

(B)    ν ≤ α + κ,    T ≤ G ≤ T + 2,    (T − 2)² + (G − 2)² < 4.
```

**Satz.** Gilt (B) und R0 > 1, dann läuft jeder Verlauf mit Infizierten in das Gleichgewicht, und dieses ist stabil. β_A, β_I ≥ 0 sind beliebig.

„Mit Infizierten“ heißt a(0) + y(0) > 0, bei β_I = 0 a(0) > 0.

**Bedeutung von T ≤ G.** Exakt gilt (3)  A g (G − T) = δ(κ − ν) − (γ − ν)(α + κ − ν). Für ν ≤ α + κ ist T ≤ G also genau die Ungleichung aus Lücke 2, das Gegenteil der Bedingung in PR 56, Teil B.
Offen bleiben dort nur Raten, die eine der beiden anderen Bedingungen in (B) verletzen.

**Beispiele.** Lücke 2: α = 0,1; κ = 0,2; γ = 0,15; δ = 0,3; ν = μ = 0 gibt T = 2,67, G = 3. Lücke 1, SEIRS mit Impfung: α = 1; κ = 0; γ = δ = 0,2; ν = 0,5; μ = 0 gibt T = 3,14, G = 3,5.

## 3. Beweis

**Schritt 0, Bereich.** Sei X₀ = (μ + δ)/A. Aus x' ≤ A(X₀ − x) folgt: {x ≤ X₀} wird nicht mehr verlassen. Jeder Verlauf mit Infizierten erreicht diese Menge. Sonst wäre immer x > X₀,
und L = a + (X₀β_I/g) y erfüllte L' ≥ r(R0 − 1)a ≥ 0. L ist beschränkt, also ∫a dt < ∞, damit a → 0 und y → 0, also L → 0. L wächst aber und ist nach kurzer Zeit positiv, ein Widerspruch.
Ab jetzt sei x ≤ X₀. Wegen R0 = X₀/x* heißt das σ ≤ R0 − 1.

**Schritt 1, Funktion.** s, e, v, σ, ε, v̂, ρ, q, B, G(·) und V₀ = G(a) + (qB/(αa*)) G(y) wie in der Vorarbeit. Dort steht

V₀'/B = σε + qW,   W = σεw − w²/(1 + w),   w = ρ − 1 > −1,   v̂ = ε + (1 + ε)w.

(Die Zahl G in (B) hat mit der Funktion G(·) nichts zu tun.) Setze **h = (T + G)/2 − 1** und **M = (TG + 1)/2 − h**. Aus ν ≤ α + κ folgt G ≥ 1 und T ≥ 1, also h ≥ 0. Weiter
sei V = V₀ + S mit S = (k/2)û² + pûŷ + (n/2)ŷ² und

k = B/(2A x* a*),   p = k(r + δ − A)/α,   n = (k/g)·[2AMg²/α² − δ(r + δ − A)/α].

Mit τ = x*/a*, X = √τ σ, Y = ε/√τ, Z = v̂/√τ gilt längs des Modells **exakt** (`symbolic.py`)

```
(4)    −S' = B(σε + R),      R = ½X² + ½Y² + hXZ + MZ² − (1 − h)YZ,
(5)    τ = T/(R0 − 1).
```

Also V'/B = qW − R = −(1 − q)R − q(R − W). **Zu zeigen: R > 0 und R > W außerhalb des Gleichgewichts, für s ≥ 0, e, v > 0.**

**Schritt 2, R > 0.** Sei Δ = TG − 2h². Die dritte Bedingung in (B) ist gleichwertig zu Δ > 0, denn 4h² = (T + G − 2)² < 2TG ist ausmultipliziert genau der Kreis. Ferner

(6)   2M = Δ + h² + (1 − h)² .

Das Minimum von R über X und Y ist ½Z²[2M − h² − (1 − h)²] = ½ΔZ². Also ist R positiv definit.

**Schritt 3, R > W.** Ist σεw ≤ 0, so ist W ≤ 0 und nichts zu zeigen. Sonst sind σ, ε, w ≠ 0, und es bleiben vier Fälle. Wegen (6) ist 2M > (1 − h)², das heißt

(7)   ½t² ± (1 − h)tZ + MZ² ≥ 0 für alle t, mit > bei Z ≠ 0.

**Fall 1: σ, ε, w > 0.** Dann ist v̂ > ε > 0 und W < σ(v̂ − ε)ε/e < σ(v̂ − ε) = X(Z − Y). Und R − X(Z − Y) = ½(X + Y)² − (1 − h)(X + Y)Z + MZ² > 0 nach (7).

**Fall 2: σ < 0, ε > 0, w < 0.** Dann ist v̂ < ε. Es ist W = (ε − v̂)/(ev)·[|σ|εv − (ε − v̂)] und |σ| ≤ 1.
Für v̂ ≤ 0 ist |σ|εv ≤ εv ≤ ε ≤ ε − v̂, also W ≤ 0. Für v̂ > 0 ist die Klammer |σ|εv̂ + v̂ − (1 − |σ|)ε ≤ |σ|εv̂ + |σ|v̂ = |σ|v̂e, also W ≤ |σ|(ε − v̂)v̂/v < |X|(Y − Z).
Mit t = |X| − Y ist R − |X|(Y − Z) = ½t² + (1 − h)tZ + MZ² ≥ 0 nach (7).

**Fall 3: σ < 0, ε < 0, w > 0.** Sei b = |σ| ≤ 1, a = |ε| < 1, z = −v̂ = a − (1 − a)w < a (hier ist a nicht der Anteil im ersten Stadium). Dann

W ≤ b(aw − w²/(1 + w)) = b z w/(1 + w).

Für z ≤ 0 ist W ≤ 0. Für z > 0 ist mit Q = a² + 2Mz² − 2(1 − h)az, nach der Ungleichung vom arithmetischen und geometrischen Mittel in τ,
R = ½τb² + Q/(2τ) + hbz ≥ b(√Q + hz). Nach (6) ist Q = (a − (1 − h)z)² + (Δ + h²)z², und a − (1 − h)z ≥ hz ≥ 0. Also Q ≥ (Δ + 2h²)z² = TG z² ≥ z² und R ≥ bz > W.

**Fall 4: σ > 0, ε < 0, w < 0.** Sei a = |ε|, z = |v̂|, ψ = |w|. Dann ist 0 < a < z < 1, ψ = (z − a)/(1 − a) < 1 und W < σaψ. Sei η = τσ. Aus (5) und Schritt 0 folgt **0 < η ≤ T**. Zu zeigen ist

τ(R − σaψ) = ½η² + ½a² + Mz² − (1 − h)az − hηz − ηaψ ≥ 0.

Teile durch z² und setze f = η/z, c = a/z ∈ (0, 1), F(c) = ½c² − (1 − h)c + M. Zu zeigen: Ψ = ½f² − hf + F(c) − cψf ≥ 0. Sei K(f, c) = ½f² − hf + F(c) − cf.

*K(f, c) ≥ 0 für 0 ≤ f ≤ T, 0 ≤ c ≤ 1:* K ist konvex in c mit Ableitung c − (1 − h) − f.

- f ≥ h: Das Minimum über [0, 1] liegt bei c = 1. Dort ist F(1) = ½TG und 1 + h = (T + G)/2, also K = ½(f − T)(f − G) ≥ 0, weil f ≤ T ≤ G.
- f < h: Das Minimum liegt bei c = 1 − h + f, falls das nicht negativ ist, und beträgt M − ½(1 − h)² − f = ½(TG − h²) − f > ½(TG + 1 − (1 + h)²) = ½(1 − (G − T)²/4) ≥ 0 wegen G − T ≤ 2.
  Sonst liegt es bei c = 0 und beträgt ½f² − hf + M ≥ M − ½h² > 0.

*Ist f ≤ T,* so folgt Ψ ≥ K(f, c) ≥ 0 aus ψ ≤ 1.

*Ist f > T,* so ist z = η/f ≤ T/f < 1. Aus a = cz folgt ψ = z(1 − c)/(1 − cz), das wächst in z, also ψ ≤ T(1 − c)/(f − cT) und cψf ≤ cT·(f − cf)/(f − cT) ≤ cT. Ferner ist T ≥ h (wieder G − T ≤ 2), also wächst
½f² − hf für f ≥ T. Zusammen Ψ ≥ ½T² − hT + F(c) − cT = K(T, c) ≥ 0.

**Schritt 4, Schluss.** V' < 0 außerhalb des Gleichgewichts, solange x ≤ X₀. Der Zustandsraum ist beschränkt, V dort nach unten beschränkt, und V → ∞ für a → 0, bei q > 0 auch für y → 0. Nach dem Start
werden a und y sofort positiv (Vorarbeit, Schritt 5) und bleiben von 0 weg: a wegen V ≤ V(t₀), y bei q > 0 ebenso und bei q = 0 wegen y' = αa − gy. Nach LaSalle geht jeder Verlauf ins Gleichgewicht. **Stabilität:** S muss nicht positiv sein. Hätte aber ein Zustand z ≠ x* mit x ≤ X₀ den Wert V(z) ≤ V(x*), so fiele V
längs seines Verlaufs unter V(x*) und könnte nicht gegen V(x*) gehen. Also ist V > V(x*) überall sonst. Wegen x* < X₀ gilt das in einer Umgebung, und x* ist stabil. ∎

**Nachgerechnet** (`theorem.py`): V' direkt aus dem Modell, Zustände ab 10⁻⁸, R0 − 1 zwischen 10⁻⁴ und 10⁴, q = 0, 1 und zufällig. Kein Verstoß bei 7.862 Ratensätzen. Kontrolle: Dieselben Formeln außerhalb von (B) scheitern bei 3.192 von 7.862.
Beim Entwickeln fielen so 15 Verstöße auf, alle mit ν > α + κ. Der Beweis benutzt ν ≤ α + κ, die Bedingung fehlte nur im Programm.

## 4. Was offen bleibt und woran es hängt

- **Lücke 2:** Raten mit T ≤ G, aber außerhalb von Kreis oder Streifen. Das ist vor allem kleines γ (G groß) oder lange Immunität bei langsamer Impfung und wenig Geburten (T groß, denn (B) verlangt T < 4).
- **Lücke 1:** dazu alle Raten mit T > G und alle mit ν > α + κ.
- In beiden gilt weiter der Satz aus der Vorarbeit für nicht zu großes q.

**Woran es hängt.** Die Funktion V kommt ohne Term in x allein aus. Nahe R0 = 1 (τ → ∞) legt das die quadratische Form fest: Ist y noch verschwindend klein, muss û·(Aû + (r + δ − A − αp/k)â) für alle Zustände mit x < x*
gleichmäßig nichtnegativ sein, und das erzwingt das hier gewählte Verhältnis p/k (Überlegung, kein ausgeschriebener Beweis). Danach ist nur noch n frei, und der Kreis in (B) ist die Bedingung, dass n existiert, wenn man für alle q
dieselbe Form will. Für mehr braucht es einen zusätzlichen Term θG(x). Numerisch passt der überall (Vorarbeit, Abschnitt 5), aber ich habe keine Formel und keinen Existenzbeweis.

## 5. Gegenbeispiele bei langer Immunität

`long_immunity.py` simuliert beide Lücken außerhalb von (B), mit δ zwischen e⁻⁷ und e⁻² und den übrigen Raten bis e³, bevorzugt schwach gedämpft und mit großem q. 14.850 Verläufe zu 2.475 Ratensätzen, alle im Gleichgewicht.
Kontrolle: Mit zwölf Immunstufen statt einer bleiben 225 von 540 Verläufen in Wellen. Die Kontrolle benutzt δ ab e⁻⁴, weil die Wellen sonst zu langsam zum Simulieren sind. Das ist ein Hinweis, kein Beleg.

## 6. Schwachstellen

- Zuerst zu lesen: Schritt 3, Fall 4, und dort f > T. Das ist die einzige Stelle, an der x ≤ X₀ gebraucht wird, und die Ungleichung ist dort scharf (Gleichheit im infektionsfreien Zustand).
- Neuheit: siehe Vorarbeit. Nur eine Stadt.
