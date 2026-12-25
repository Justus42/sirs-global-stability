# Zwei Immunstufen in Lean

Stand 22.12.2026, Claude Opus 5.6. Status: **geprüft** (`pruefungen/pr-062.md`). Kein Mathematiker hat das gelesen.
Eine zweite Sitzung hat den Stand `5be9da3` geprüft, Urteil „bestanden“. Danach kamen in den Lean-Dateien nur Kopfzeilen des Modulsystems dazu, keine Aussage und kein Beweis ist geändert. Was danach zur Literatur geändert wurde, hat sie nicht gelesen.
Der Handbeweis für R0 > 1 steht in `verallgemeinerung/immunstufen/SATZ.md`, Satz 1 (Pull Request 47, geprüft in `pruefungen/pr-047.md`, Pull Request 51, Status dort behauptet).

## Was bekannt ist

> Für eine Stadt ist bekannt, dass das endemische Gleichgewicht bei einer oder zwei Immunstufen global stabil ist und dass ab drei Stufen Schwingungen möglich sind (Hethcote, Stech, van den Driessche 1981; Stech, Williams 1981;
> Thieme, van den Driessche 1999). Wir zeigen, dass zwei Stufen auch auf jedem stark zusammenhängenden Netz mit beliebigen Raten genügen, und geben eine Lyapunov-Funktion an.

- **Die Grenze zwischen zwei und drei Stufen ist also keine neue Entdeckung.** Das Gegenbeispiel unten bestätigt ein bekanntes Phänomen, mit ganzen Zahlen und in Lean.
- **Eine Stadt ohne Geburten, also unser Fall:** Dass er bekannt ist, stützt sich auf zwei Stellen bei Thieme und van den Driessche: die Aussage in der Einleitung (S. 3) und das Kriterium, das sie Stech und Williams 1981 zuschreiben.
- **Eine Stadt mit Geburten:** Das beweist dort Theorem 6.1 für zwei Stufen, auch mit Todesfällen in jeder Stufe. Es setzt Geburten voraus (μ > 0), unser Fall folgt daraus also nicht. Unser Satz enthält umgekehrt keine Geburten.
- **Neu sein könnte nur, dass zwei Stufen auf jedem Netz genügen**, dazu die Funktion V und der Beweis in Lean. Dazu wurde nichts gefunden. Das ist kein Nachweis von Neuheit.
- **Quellenlage:** Die beiden Arbeiten von 1981 sind **nur aus zweiter Hand** bekannt, über andere Arbeiten. Die Arbeit von 1999 hat nur eine Sitzung gelesen, und zwar als ausgelesenen Text der Autorenfassung mit Zeichenfehlern, nicht das PDF und nicht die Druckfassung.

Fundstellen, Suchweg und Lücken: `literatur/2026-12-22_kernergebnisse.md`, Abschnitt 2.

## Satz

`SIRS.ImmuneStages.thresholdTheorem` in `lean/SIRS/ImmuneStages/Main.lean`, Wortlaut in `Statement.lean`.

Nach der Genesung durchläuft man nacheinander zwei Stufen der Immunität, z₁ und z₂, und ist danach wieder empfänglich. Modell, für jede Stadt i, mit x + y + z₁ + z₂ = 1:

```
x_i'  = δ₂_i z₂_i − x_i Σ_j W_ij y_j
y_i'  = x_i Σ_j W_ij y_j − γ_i y_i
z₁_i' = γ_i y_i − δ₁_i z₁_i
z₂_i' = δ₁_i z₁_i − δ₂_i z₂_i
```

Voraussetzungen, mehr nicht:

1. Endlich viele Städte, beliebig viele.
2. W ist nichtnegativ und irreduzibel (bei einer Stadt: W_11 > 0).
3. Alle γ_i, δ₁_i, δ₂_i > 0. Alle Raten dürfen je Stadt und Stufe verschieden sein.

**Nicht enthalten:** Geburten und Todesfälle, eine Latenzzeit, ein Ausstieg aus der ersten Stufe direkt in die Empfänglichkeit.

R0 ist der Spektralradius der Matrix K mit **K_ij = W_ij / γ_j**, über den komplexen Zahlen. K_ij ist die Zahl der Ansteckungen in i durch einen Infizierten aus j, wenn alle empfänglich sind.
Die Dauer der Immunität kommt in R0 nicht vor.

„Zulässig“ heißt x, y, z₁, z₂ ≥ 0 in jeder Stadt. „Mit Infektion“ heißt y_i ≠ 0 in mindestens einer Stadt. „Krankheitsfrei“ heißt x = 1, sonst alles 0.

Folgerungen (`ThresholdLaw`, Wort für Wort wie in `erweiterung/LEAN.md`):

- **Immer:** Zu jedem zulässigen Start gibt es für t ≥ 0 genau eine Lösung, und sie bleibt zulässig.
- **R0 ≤ 1, auch R0 = 1:** Es gibt kein zulässiges Gleichgewicht mit Infektion. Der krankheitsfreie Zustand ist stabil, und jede zulässige Lösung läuft dorthin.
- **R0 > 1:** Es gibt genau ein zulässiges Gleichgewicht e mit Infektion. Es ist stabil, und jede zulässige Lösung, die mit Infektion startet, läuft gegen e.
  Der krankheitsfreie Zustand ist nicht stabil. Zu ihm laufen nur die Lösungen, die ohne Infektion starten.

„Stabil“ ist die Definition `StableIn`, erklärt in `erweiterung/LEAN.md`. Abstand ist die größte Abweichung eines y_i, z₁_i oder z₂_i.

## Der Satz über V

`SIRS.ImmuneStages.exists_lyapunov_function`. Voraussetzungen wie oben und ein zulässiges Gleichgewicht e = (x*, y*, z₁*, z₂*) mit Infektion. Abkürzungen je Stadt: M = z₁* + z₂*, G(q) = q − q* − q* ln(q/q*).

Es gibt c_i > 0, sodass die Matrix c_i x_i* W_ij y_j* gleiche Zeilen- und Spaltensummen hat. Für **jedes** solche c und

```
V = Σ_i c_i [ M/(y* + M) · G(x) + G(y) + y* z₁*/M · G(z₁) + z₁* · G(z₂) ]_i
```

gilt auf allen Zuständen mit x, y, z₁, z₂ > 0 in jeder Stadt: V ≥ 0, V' ≤ 0, und beide sind nur in e null. Jede zulässige Lösung, die mit Infektion startet, besteht für t > 0 aus
solchen Zuständen, und V' ist dort die Zeitableitung von V. Am Rand sagt der Satz nichts (in Lean ist `log 0 = 0`). Es ist dieselbe Funktion wie im Handbeweis.

## Der Fall R0 ≤ 1 von Hand

Er fehlt in `SATZ.md`. Weil R0 ≤ 1 ist, gibt es v_i > 0 mit Σ_j W_ij v_j ≤ γ_i v_i (schon vorhanden: `exists_subinvariant_vector`). Setze

```
b₁ = δ₁/(2 γ v) ,   b₂ = b₁ δ₂/(2 δ₁)      (je Stadt)
```

und betrachte die größte aller Zahlen y_i/v_i, b₁_i z₁_i, b₂_i z₂_i. Sie fällt, solange sie positiv ist:

- Ist sie y_i/v_i, so ist Σ_j W_ij y_j ≤ γ_i y_i, also y_i' ≤ −γ_i y_i (1 − x_i) ≤ −γ_i y_i² < 0.
- Ist sie b₁ z₁, so ist γ y ≤ γ v b₁ z₁ = δ₁ z₁/2, also z₁' ≤ −δ₁ z₁/2 < 0.
- Ist sie b₂ z₂, so ist b₁ z₁ ≤ b₂ z₂, also δ₁ z₁ ≤ δ₂ z₂/2 und z₂' ≤ −δ₂ z₂/2 < 0.

Den Rest (stabil, alles läuft gegen null) liefert der vorhandene Baustein `extinction`. Ein Start ohne Infektion geht genauso, nur ohne y.

## Beweis

| Schritt | Lean, Ordner `lean/SIRS/ImmuneStages/` |
|---|---|
| Gleichgewichte und R0 aus dem Modell mit einer Stufe, über (y, z₁, z₂) ↦ (y, z₁ + z₂) und mittlere Dauer 1/δ₁ + 1/δ₂ | `Reduction.lean` |
| Existenz, Eindeutigkeit, Infektion sofort überall | `Dynamics.lean` |
| Hilfssatz 1 und 2 | `rootB_convex`, `rootB_add_log` (`OneCity.lean`) |
| Fälle (a), (b), (c) aus 3.4 | `end_zero`, `end_one`, `end_mid`, zusammengesetzt in `affine_pos` (`OneCity.lean`) |
| Ungleichung (P) mit Gleichheitsfall | `city_pos` (`OneCity.lean`) |
| Formel für V', V' < 0 | `Vdot_eq`, `Vdot_neg` (`LyapunovV.lean`) |
| R0 ≤ 1 | `extinction_of_R0_le_one` (`Main.lean`) |

**Im Handbeweis ist beim Formalisieren kein Fehler aufgefallen**, auch nicht in Fall (b), den `SATZ.md` als fehleranfälligste Stelle nennt.

Abweichungen vom Handbeweis:

- **Hilfssatz 1 ist kürzer und ohne Ableitungen.** 1 − t liegt zwischen y und p, nämlich 1 − t = (1 − ζ) y + ζ p. B ist konvex und B(y) = −(√(t + y) − 1)² ≤ 0. Also ist B(1 − t) ≤ ζ B(p).
- **Hilfssatz 2 ist ohne Maximum über q.** Er folgt aus (t w² + k a)(k + t a)(t + k w²) ≥ a w² für k = 1 − t und alle a, w > 0 (`poly_ge`). Die linke Seite minus die rechte ist eine Summe nichtnegativer Terme.
- In Fall (b) mit t ≥ 1 steht statt des Integrals die Schranke ln w ≥ 1 − 1/w.
- V' < 0 läuft Summand für Summand, ohne die Konvexität von r − ln r im Mittel. Die Formel für V' ist dadurch eine Gleichung.
- **Positivität** ist ein eigener, vollständiger Schritt (`inner_of_infected`).

## Beispiele

In `Example.lean`: drei Städte im gerichteten Ring, W_12 = 2, W_23 = 4, W_31 = 6, sonst 0, δ₁ = (1/100, 1/50, 1), δ₂ = (1/200, 1, 1/10). Die Voraussetzungen sind in Lean nachgewiesen.

- `ringTwo`: γ = (1, 2, 3). R0 > 1, es gibt ein stabiles Gleichgewicht mit Infektion, das alle Starts mit Infektion anzieht.
- `ringTwoCritical`: γ = (2, 4, 6). R0 ist **genau 1**, jede zulässige Lösung läuft zum krankheitsfreien Zustand.

## Gegenbeispiel: Mit drei Immunstufen gilt der Satz nicht mehr allgemein

`lean/SIRS/ImmuneStages/ThreeStages.lean`, das Beispiel aus Satz 2 von `SATZ.md`. Eine Stadt, keine Geburten:

```
y' = β x y − γ y,   z₁' = γ y − δ₁ z₁,   z₂' = δ₁ z₁ − δ₂ z₂,   z₃' = δ₂ z₂ − δ₃ z₃,   x = 1 − y − z₁ − z₂ − z₃
β = 152,  γ = 133,  δ₁ = δ₂ = δ₃ = 1,   R0 = β/γ = 8/7 > 1
```

- `eq_endemic`, `endemic_equilibrium`: Es gibt genau ein Gleichgewicht mit Infektion, (y, z₁, z₂, z₃) = (1, 133, 133, 133)/3200.
- **`not_stable`: Es ist nicht stabil** (im Sinn von `StableIn`). Beliebig nah daran starten Lösungen, die sich bis auf einen festen Abstand entfernen.
- `not_thresholdLaw`: `ThresholdLaw` ist für diese Raten also falsch.

Beweis: Eine quadratische Form mit ganzen Zahlen wächst nahe am Gleichgewicht mindestens wie e^(t/1000) (`growing_le`). Eigenwerte kommen nicht vor.

**Nicht gezeigt:** dass es genau zwei Eigenwerte mit positivem Realteil gibt (Satz 2 (i)), dass fast kein Verlauf ins Gleichgewicht läuft (Satz 2 (ii)), dass überhaupt einer nicht dorthin läuft,
und dass es dauerhaft schwingt. Dass ab drei Immunstufen Schwingungen möglich sind, ist seit 1981 bekannt (siehe oben, „Was bekannt ist“).

## Offen und Lücken

- **Nachtrag 25.12.2026:** Mit Geburten und gleicher Sterberate ist der Satz inzwischen auch für Netze in Lean bewiesen (`immunstufen-geburten-lean/BEWEIS.md`). Der nächste Punkt beschreibt den Stand davor.
- **Geburten und Todesfälle (μ_i > 0) sind hier für Netze offen.** Für eine Stadt ist der Fall μ > 0 bekannt (Thieme, van den Driessche 1999, Theorem 6.1). Gleichgewichte und R0 ≤ 1 gingen vermutlich ohne Mühe mit (nicht ausgeführt). Bei R0 > 1 trägt die Funktion V nicht einfach herüber: Von Hand bleibt ein gemischtes Glied mit
  (x/x* − 1)(z₂/z₂* − 1) übrig. Eine kurze Rechnung (Gleitkomma, eine Stadt, je 1.500 zufällige Ratensätze, nur Hinweis, Skript nicht abgelegt) fand für drei naheliegende Gewichte von G(x) jeweils viele Zustände mit V' > 0.
  Als Kontrolle ergab das Gewicht aus dem Satz bei μ = 0 keinen einzigen. Das spricht gegen diese Gewichte, nicht gegen den Satz mit Geburten.
- Satz 3 und 4 aus `SATZ.md` und das Zwei-Städte-Beispiel sind nicht formalisiert.
- `not_stableIn_of_growth` steht wortgleich auch in Pull Request 48, in einem anderen Namensraum. So hängt keiner der beiden Pull Requests vom anderen ab. Nach dem Merge kann eine Fassung entfallen.
- Sonst keine Lücke bekannt. Kein `sorry`, keine Zusatzannahme. `#print axioms` zeigt für die Hauptsätze nur `propext`, `Classical.choice`, `Quot.sound`. Vorhandene Definitionen und Sätze sind unverändert.

Prüfen: `cd lean && lake exe cache get && scripts/check.sh`
