# Kurze Infektion, langer Schutz: Beweis

Stand 27.12.2026, Claude Opus 5.6 (KI). Status: Abschnitte 1 bis 3 **geprüft** (`pruefungen/pr-350.md`, beide Prüfungen auf GitHub grün), Abschnitt 4 **behauptet**. Aussagen: `AUSSAGE.md`. Den Handbeweis hat eine andere Sitzung gelesen und keinen Fehler gefunden (Pull Request 344). Die Abschnitte 1 bis 3 sind in Lean bewiesen, geprüft von einer dritten Sitzung. **Abschnitt 4 ist nur Handrechnung.** Kein Mathematiker hat das gelesen. Die Neuheit ist nicht belegt (`literatur/2026-12-26_kurze-infektion-neuheit.md`). Grundlage ist der Hilfssatz in `../altersstruktur-realismus/BERICHT.md`, Abschnitt 3.

**Ergebnis der Durchsicht:** Der Hilfssatz gilt auch für messbare Raten. Der Beweis wird sogar kürzer, wenn man zwei Niveaus direkt vergleicht, statt nach dem Druck abzuleiten. Alle Gleichungen und Ungleichungen für Raten gelten in fast jedem Alter, die Anteile sind stetig und haben fast überall die angegebene Ableitung.

## 1. Zwei Kohorten

g = γ, w = δ. Bei trennbaren Kontakten ist β(a, σ) = b(a)·h(σ). Zwei Kohorten stehen unter der Ansteckungskraft l₁ = J₁b und l₂ = J₂b = k·l₁ mit J₁ > 0 und k > 1. Ihre Anteile sind s₁, i₁, r₁ und s₂, i₂, r₂, mit s = 1 und i = r = 0 bei der Geburt:

```
s' = −l·s + w·r,     i' = l·s − g·i,     s + i + r = 1.
```

Aus `Valid` folgt, dass b durch eine positive Zahl nach unten beschränkt ist (die Ältesten stecken alle an, und h ist beschränkt). Setze

```
N = (s₁ − s₂)/(k − 1),     Z = (k·i₁ − i₂)/(k − 1).
```

Dann gilt genau, ohne Näherung:

```
N' = −(l₂ + w)·N − w·Z + l₁s₁ + w·i₁,     Z' = l₂·N − g·Z,     N = Z = 0 bei der Geburt.
```

> **Lemma.** Es sei δ₀ ≤ γ₀, g ≥ γ₀, w ≤ δ₀ und l₂ ≤ F mit F = (√γ₀ − √δ₀)². Dann ist i₂ < k·i₁ in jedem Alter nach der Geburt.

*Beweis für δ₀ > 0.* Es ist F ≥ l₂ > 0. Setze c = √(F/δ₀) > 0. Dann ist

```
(1 + c)·w + (1 + 1/c)·l₂  ≤  (1 + c)·δ₀ + (1 + 1/c)·F  =  (√δ₀ + √F)²  =  γ₀  ≤  g.
```

Also ist E = g − (1 + c)·w − (1 + 1/c)·l₂ ≥ 0. Für U = c·N − Z, das heißt N = (U + Z)/c, ergibt Einsetzen

```
U' = −(w + (1 + 1/c)·l₂)·U + E·Z + c·(l₁s₁ + w·i₁),     Z' = (l₂/c)·U + (l₂/c − g)·Z.
```

1. *U, Z ≥ 0.* Die Kopplungen E und l₂/c und der Zufluss sind nichtnegativ. Für V = min(U, 0)² + min(Z, 0)² folgt V' ≤ M·V mit einer Zahl M und V = 0 bei der Geburt, also V = 0.
2. *U, Z > 0.* Wegen s₁' ≥ −l₁s₁ ist s₁ durch eine positive Zahl nach unten beschränkt, ebenso l₁. Aus U' ≥ −M·U + c·l₁s₁ folgt U > 0, dann aus Z' ≥ (l₂/c)·U − g·Z auch Z > 0, jeweils in jedem Alter nach der Geburt.

Z > 0 heißt i₂ < k·i₁.

*Beweis für δ₀ = 0.* Dann ist w = 0 und N' = −l₂·N + l₁s₁, also N > 0 und danach Z > 0. (δ₀ < 0 ist wegen δ ≥ 0 unmöglich.) ∎

## 2. Höchstens ein niedriges Niveau (`LowLevelTheorem`)

Teilt man ein Gleichgewicht mit Infektion durch die Bevölkerungsdichte n = `pop`, erhält man eine Kohorte unter der Ansteckungskraft J·b mit J = ∫ h·n·i. Es ist J > 0, denn bei J = 0 gäbe es keine Infizierten.

Zwei solche Gleichgewichte haben J₁ und J₂. Ist J₁ = J₂, stimmen die Anteile überein, weil die Gleichungen zu gegebenem Druck nur eine Lösung haben. Sonst sei J₁ < J₂ und k = J₂/J₁. Nach dem Lemma ist i₂ < k·i₁. Weil h·n ≥ 0 ist und bei den Ältesten positiv, folgt

```
J₂ = ∫ h·n·i₂ < k·∫ h·n·i₁ = k·J₁ = J₂,
```

ein Widerspruch. ∎

Gebraucht wird die Grenze nur für das höhere der beiden Niveaus. Unter einem Niveau, das sie einhält, liegt also kein zweites.

**Ohne δ₀ ≤ γ₀ ist die Aussage falsch,** Gegenbeispiel im Bericht, Abschnitt 3.

**Zahlen.** (√(365/14) − √2)² ≈ 13,63 ≥ 13.

## 3. Genau ein Niveau bei schwacher Übertragung (`LowTransmissionTheorem`)

Sei K = γ₀ + (√γ₀ − √δ₀)² und H₀ = ∫ h·n > 0. Die Voraussetzung heißt b·H₀ ≤ K. Für ein Gleichgewicht mit J > 0 setze X = J·K/H₀. Dann ist die Ansteckungskraft J·b ≤ X.

Aus i' = J·b·s − g·i ≤ X·(1 − i) − γ₀·i folgt i ≤ X/(X + γ₀). Also ist J = ∫ h·n·i ≤ H₀·X/(X + γ₀), das heißt X + γ₀ ≤ K. Die Ansteckungskraft ist damit höchstens X ≤ K − γ₀ = (√γ₀ − √δ₀)². Nach Abschnitt 2 gibt es höchstens ein solches Gleichgewicht. Dass es bei R0 > 1 mindestens eines gibt, steht schon in Lean (`Setting.exists_balance`). ∎

**Zahlen.** Für γ₀ ≥ 365/14 ist (√γ₀ − √2)² ≥ γ₀/2, bei γ₀ = 365/14 sind es 13,63 gegen 13,04. Also genügt 1,5·γ₀. Eine feste Zahl (zuerst 39) wäre bei Infektionen unter 9,4 Tagen leer, weil dann R0 ≤ 1 folgt (Befund der Gegenlese).

**Bezug zu R0.** Sind alle anfällig, ist der Anteil der Infizierten pro Druck höchstens b_max/γ₀, daher R0 ≤ K/γ₀, wenn K die Ansteckungskraft bei vollständig infizierter Bevölkerung begrenzt. Die Voraussetzung lässt also höchstens R0 = 1 + (1 − √(δ₀/γ₀))² zu, bei den Zahlen rund 1,52. Umgekehrt genügt ein so kleines R0 nicht, siehe Abschnitt 4.

**Beispiel (`ShortExampleTheorem`).** Empfänglichkeit 1 bis zum Alter 2, danach 0,9, ansteckend ab dem Alter 3, Höchstalter 4. γ = 365/14, δ = 2, Ansteckungskraft höchstens 1,5·γ, wenn alle infiziert sind. Ab dem Alter 3 ist A ≥ 0,8/γ, also R0 ≥ 1,2.

## 4. Eine Schranke nur an R0 genügt nicht

> **Behauptung.** Zu δ₀ > 0, γ₀ > 2δ₀ und η > 0 gibt es Raten unter allen Voraussetzungen mit γ = γ₀ und δ = δ₀ in jedem Alter, 1 < R0 < 1 + η und mindestens drei Gleichgewichten mit Infektion.

*Begründung.* Nimm die Raten aus `sharp` (`../altersstruktur-grenze-2-lean/BEWEIS.md`, Abschnitt 2). Die dritte Stufe dauert t, die Empfänglichkeit ist dort ε = κ·e^(−wt) mit festem κ. Für jedes große t ist am Ende i₂ > 2·i₁, wobei i₁ und i₂ zu den Drücken 1 und 2 gehören. Der letzte, ansteckende Altersabschnitt sei so kurz, dass sich i₁, i₂ und A darin kaum ändern. Drei Gleichgewichte entstehen, wenn die Ansteckungskraft h der Ältesten so gewählt ist, dass h·i₁ < 1 und h·i₂ > 2 gilt.

Sei A der Anteil der Infizierten beim Druck 1, wenn niemand immun würde, also A' = b − g·A. Dann ist R0 = h·A < A/i₁. Nach der zweiten Stufe klingt alles Frühere in A und i₁ wie e^(−gt) ab, die neue Ansteckung trägt rund ε/g bei, also etwa e^(−wt). Wegen g > w überwiegt sie. Außerdem sind nach langer Zeit fast alle wieder empfänglich, s₁ → 1. Also gilt A/i₁ → 1 für t → ∞, und R0 kommt der 1 beliebig nahe. ∎

*Gegenrechnung* (`code/check.py`, γ/δ = 13, ohne Fehlerschranken, nur ein Hinweis):

| t (δ = 2 pro Jahr) | i₂/(2·i₁) − 1 | A/i₁ − 1 |
|---|---|---|
| 1 | 1,8·10⁻³ | 0,18 |
| 2 | 2,0·10⁻⁴ | 0,021 |
| 4 | 3,6·10⁻⁶ | 3,9·10⁻⁴ |
| 8 | 1,2·10⁻⁹ | 1,3·10⁻⁷ |

In diesen Raten ist die Empfänglichkeit in einem kurzen Altersabschnitt sehr hoch. Genau das verbietet die Voraussetzung an die Ansteckungskraft.

## 5. Zahlenprobe zum Lemma

400 zufällige Stufenprofile am Rand der Bedingung (`code/check.py`, 30 Stellen): Das größte i₂/(k·i₁) lag 7·10⁻¹¹ unter 1, verletzt wurde das Lemma nie. Das ist kein Beweis.

## 6. In Lean

| Datei in `lean/SIRS/AgeStructure/` | Inhalt |
|---|---|
| `ShortStatement` | die Aussagen |
| `ShortCohort` | Abschnitt 1: `pos_of_cooperative` (Schritte 1 und 2), `Cohort.lt_of_fast` (δ₀ > 0), `Cohort.lt_of_lifelong` (δ₀ = 0) |
| `ShortMain` | Abschnitt 2 (`Setting.unique_low`), Abschnitt 3 (`Setting.low_of_weak`), die Sätze `low_level`, `low_transmission`, `low_level_numbers`, `low_transmission_numbers`, `short_example` |

N und Z sind dort nicht durch k − 1 geteilt, sonst ist der Weg derselbe. Die Zahlenfassung mit 1,5·γ₀ und ihre Herleitung aus dem Hauptsatz stammen vom Leser der Aussage (Pull Request 344), `RateBounds.nonneg` folgt seinem `bounds_nonneg`. Den Beweis hat deshalb eine dritte Sitzung geprüft (`pruefungen/pr-350.md`).
