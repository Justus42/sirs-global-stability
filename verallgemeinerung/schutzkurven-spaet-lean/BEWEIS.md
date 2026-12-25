# Zwei Schutzzustände mit beliebigen positiven Raten, wie es in Lean steht

Stand 25.12.2026, Claude Opus 5.6 (KI). **Status: geprüft**, siehe `pruefungen/pr-249.md`. Lean nimmt den Beweis an, ohne Lücke und nur mit den drei üblichen Axiomen. Eine andere Sitzung hat die Aussage vor dem Beweis gelesen und am Lean-Code nichts beanstandet. Den Beweis hat eine weitere Sitzung desselben KI-Modells geprüft, ohne Befund am Beweis. Beide GitHub-Prüfungen sind grün. Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Zur Neuheit wird nichts behauptet.

Grundlage: Satz 1 in `../schutzkurven-spaet/SATZ.md`, gegengelesen in `pruefungen/pr-237.md`. Für Städte mit schnellem direktem Verlust (ε ≥ δ₂) ist der Beweis hier ein **anderer** als dort, siehe Abschnitt 4.

## 1. Was bewiesen ist

`SIRS.LateWaning.thresholdTheorem` in `lean/SIRS/LateWaning/Main.lean`, Wortlaut in `Statement.lean` (`ThresholdTheorem`). Modell, für jede Stadt i, mit x + y + z₁ + z₂ = 1:

```
x_i'  = ε_i z₁_i + δ₂_i z₂_i − x_i Σ_j W_ij y_j
y_i'  = x_i Σ_j W_ij y_j − γ_i y_i
z₁_i' = γ_i y_i − (δ₁_i + ε_i) z₁_i
z₂_i' = δ₁_i z₁_i − δ₂_i z₂_i
```

Nach der Genesung ist man im ersten Schutzzustand z₁. Von dort verliert man den Schutz direkt (Rate ε) oder wechselt nach zufälliger Zeit in den zweiten Zustand z₂ (Rate δ₁). Aus z₂ verliert man ihn mit Rate δ₂. In `SATZ.md` heißen die Raten e = ε, c = δ₁, δ = δ₂.

- ε < δ₂: Der Schutz hält erst und lässt später nach (das Risiko, ihn zu verlieren, steigt).
- ε = δ₂: Das Risiko ist konstant.
- ε > δ₂: Das Risiko fällt.

**Voraussetzungen, mehr nicht** (`Params.Valid`): endlich viele Städte. W ist nichtnegativ und irreduzibel: Jede Stadt kann jede über Umwege anstecken, bei einer Stadt heißt das W_11 > 0. Alle γ_i, δ₁_i, δ₂_i > 0, alle ε_i ≥ 0. Alle Raten dürfen je Stadt verschieden sein, auch steigendes, konstantes und fallendes Risiko im selben Netz.

R0 ist der Spektralradius der Matrix W_ij / γ_j.

> **Satz.**
> 1. Zu jedem zulässigen Start (alle Anteile ≥ 0) gibt es für t ≥ 0 genau eine Lösung, und sie bleibt zulässig.
> 2. **R0 ≤ 1:** Es gibt kein zulässiges Gleichgewicht mit Infektion. Der krankheitsfreie Zustand ist stabil, und jede zulässige Lösung läuft dorthin.
> 3. **R0 > 1:** Es gibt genau ein zulässiges Gleichgewicht mit Infektion. Es ist stabil, und jede zulässige Lösung, bei der am Anfang in mindestens einer Stadt jemand infiziert ist, läuft dorthin. Der krankheitsfreie Zustand ist nicht stabil. Startet eine zulässige Lösung ohne Infizierte, läuft sie zum krankheitsfreien Zustand.

**Vergleich mit Satz 1 von Hand.** Dort steht nur, dass bei R0 > 1 jeder zugelassene Start ins Gleichgewicht läuft. Punkt 1, Punkt 2 und der Rest von Punkt 3 stehen dort nicht im Satz. Umgekehrt erlaubt Satz 1 daneben Städte mit einer **beliebigen** Schutzkurve mit nie steigendem Risiko. Das ist hier nicht enthalten.

## 2. Was nicht enthalten ist

- Allgemeine Schutzkurven, die Regel mit dem höchstens doppelten Risiko, drei und mehr Schutzzustände.
- Geburten und Todesfälle.
- Schutz, der im zweiten Zustand nie endet (δ₂ = 0). Dort ist die Aussage im Allgemeinen falsch: In einer einzelnen Stadt stirbt die Infektion dann trotz R0 > 1 aus.
- Wie lange das Einpendeln dauert. Vorher können Wellen kommen.

## 3. Städte mit ε < δ₂

Wie in `SATZ.md`, Satz 3.1. Zahlen mit Stern sind Gleichgewichtswerte, X = x*, Y = y*, M = z₁* + z₂*, G(q) = q − q* − q* ln(q/q*), w = ε(δ₁+δ₂)/(δ₂(δ₁+ε)) (dort ω):

```
U = M/(Y+M) · G(x) + G(y) + (1−w) (Y z₁*/M) G(z₁) + z₁* (δ₂−ε)/δ₂ · G(z₂)
```

Der Verlust zerfällt in (1−w)·F₂ + w·F₁ (`mixed_identity`). F₂ ≥ 0 ist die schon bewiesene Ungleichung der zwei Immunstufen (`ImmuneStages.city_pos`). F₁ ≥ 0 (`singleLoss_nonneg`) geht in Lean ohne das Integral aus dem Handbeweis, allein mit ln L ≥ 1 − 1/L.

## 4. Städte mit ε ≥ δ₂: eine andere Funktion

`SATZ.md` benutzt für diese Städte invariante Maße und einen zitierten Satz von Paley und Wiener. Hier steht stattdessen eine ausgeschriebene Funktion. Mit

```
S = z₁ + z₂ − z₁* − z₂*            Überschuss an Geschützten
B = (δ₁+δ₂)/δ₁ · (z₂ − z₂*)        umgerechneter Überschuss im zweiten Zustand
P = X − S = x + y − Y ,   R = X − B ,   G(r) = r − X − X ln(r/X)

U = −X/(x+y) · [ Y ln(y/Y) + P ln(x/P) ] + G(P) + ε/(δ₁+δ₂) · G(R)
```

**Warum U fällt.** Mit f = Σ_j W_ij y_j und dem Rückfluss ρ = εz₁ + δ₂z₂ ≥ 0 ergibt Ausrechnen (`earlyRate_lt`)

```
U' = X f (1 − Y/y) + γ(Y − y)  −  X ρ K  +  Xγ [ (y−Y)/P − (y−Y)/x + yK ]  −  Q ,
K  = (y−Y)/((x+y)x) − Y/(x+y)² · ln( yP/(Yx) ) ,
Q  = S/P · ( εS − (ε−δ₂) δ₁/(δ₁+δ₂) · B ) − ε (B/R)(S − B) .
```

- K ≥ 0 folgt aus ln r ≤ r − 1, und die eckige Klammer ist ≤ 0 wegen ln r ≥ 1 − 1/r, beides für r = yP/(Yx) (`log_bounds`).
- Q ≥ 0, und null nur für S = B = 0 (`early_quad`). Mit g = (ε−δ₂)δ₁/(δ₁+δ₂), also 0 ≤ g < ε: Für SB ≥ 0 ist Q = εX(S−B)²/(PR) + (ε−g)SB/P. Für SB < 0 ist Q = ε(S²/P + B²/R) + g|SB|/P + ε|SB|/R.

Die ersten beiden Glieder von U' heben sich in der Summe über alle Städte höchstens weg (`infection_le`, `Vdot_neg`), genau wie bei den Städten aus Abschnitt 3. Deshalb darf man beide Arten mischen.

**Der Haken und wie er gelöst ist.** U ist nur für P > 0 und R > 0 erklärt, also für S < X und B < X. Das gilt nicht für jeden Start. Es gibt aber Zahlen 0 < h < k < X, sodass jede zulässige Lösung ab einer gewissen Zeit S ≤ h und B ≤ k erfüllt und das dann für immer gilt (`eventually_box`, `stays_box`, Datei `Box.lean`). Grund: Der größere der beiden Quotienten S/h und B/k fällt, solange er mindestens 1 ist (`faceDot_neg`), denn

```
S' ≤ γX − (γ+ε) S + g B ,      B' = (δ₁+δ₂)(S − B) .
```

Das erste nutzt nur y − Y = X − x − S ≤ X − S. Gewählt sind h und k mit γX < (γ+ε)h − gk.

## 5. Vom Einzelnen zum Netz

| Schritt | Lean, Ordner `lean/SIRS/LateWaning/` |
|---|---|
| Gleichgewichte und R0 aus dem Modell mit einer Stufe und mittlerer Schutzdauer (1 + δ₁/δ₂)/(δ₁+ε) | `Reduction.lean` |
| Existenz, Eindeutigkeit, Infektion sofort überall | `Dynamics.lean` |
| Ungleichungen für eine Stadt | `City.lean` |
| V = Σ c_i U_i, V > 0 und V' < 0 außer im Gleichgewicht, kompakte Teilmengen | `LyapunovV.lean` |
| Jede Lösung kommt in den Bereich, in dem V erklärt ist | `Box.lean` |
| Konvergenz und Stabilität für R0 > 1, Aussterben für R0 ≤ 1, der Satz | `Main.lean` |

Der Fall R0 ≤ 1 geht wie bei den zwei Immunstufen (`../IMMUNSTUFEN_LEAN.md`), mit b₁ = (δ₁+ε)/(2γv) statt δ₁/(2γv).

Bestehende Lean-Dateien sind bis auf eine Zeile in `SIRS.lean` unverändert. Benutzt werden daraus unter anderem `ImmuneStages.city_pos`, `extinction`, `tendsto_of_strictLyapunov`, `stable_of_antitone` und `exists_balancing_weights`.

## 6. Beispiele und Sonderfall

In `Example.lean`, drei Städte im gerichteten Ring mit Ansteckungsraten 2, 4, 6. Das Risiko steigt in der ersten Stadt, ist in der zweiten konstant und fällt in der dritten (`ringMixed_cases`).

- `ringMixed`: R0 > 1, stabiles Gleichgewicht mit Infektion, das alle Starts mit Infektion anzieht.
- `ringMixedCritical`: R0 ist genau 1, alles läuft zum krankheitsfreien Zustand.
- `gives_immuneStages`: Für ε = 0 folgt der Satz mit zwei Immunstufen.

## 7. Prüfen

`cd lean && lake exe cache get && scripts/check.sh`. Im Container gelaufen: Bau der neuen Dateien, `#print axioms` für den Satz und die Beispiele (nur `propext`, `Classical.choice`, `Quot.sound`), `leanchecker` für jede der acht Dateien, `source_check.py`. Der volle Lauf von `check.sh` ist nur in GitHub vorgesehen.

**Für den Prüfer:** Das Neue sind Abschnitt 4 und `Box.lean`. Die Aussage hat eine andere Sitzung vorab geprüft (SHA-256 von `Statement.lean` beginnt mit 18bb96c6).
