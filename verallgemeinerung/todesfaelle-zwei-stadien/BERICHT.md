# Netzsatz mit Todesfällen durch die Krankheit: Erkundung

Stand 24.12.2026, Claude Opus 5.6. **Kein Satz, sondern eine Erkundung.** Kein Mathematiker und keine zweite Sitzung hat das gelesen. Die kurzen Handbeweise in Abschnitt 4 sind **behauptet**. Alles Gerechnete außer `phase.py` ist Gleitkomma, also Hinweis und kein Beleg. Neuheit: nicht behauptet, die Suche war begrenzt.

## 1. Antwort

**Pendelt sich das Netz auch mit Todesfällen ein? Es hängt daran, wie die Ansteckung mit der Bevölkerungsgröße zählt.**

| Fassung, beliebig viele Städte | Kleine Störungen klingen ab | Alle Verläufe laufen ins Gleichgewicht |
|---|---|---|
| **I. Fester Zustrom, Ansteckung nach Anzahl** (Hauptfassung) | **Ja, ohne Bedingung** (behauptet, Abschnitt 4) | **Sieht nach Ja aus**, wenn Empfängliche nicht häufiger sterben als die anderen Gruppen. Kein Gegenbeispiel gefunden, **Beweis fehlt** |
| **C. Fester Zustrom, Ansteckung nach Anteil** | **Nein, nicht immer.** Ring aus gleichen Städten mit dauerhafter Welle (Zahlenbeispiel) | Nein, nicht immer |
| **B. Geburten nach Bevölkerung, Ansteckung nach Anteil** | **Nicht immer eindeutig.** Schon eine Stadt kann zwei Gleichgewichte mit Infektion haben, obwohl R0 < 1 ist | Nein, nicht immer |

- **C und B scheitern in den Suchläufen nur, wenn schon im ersten Stadium Menschen sterben.** Sterben nur Menschen im zweiten Stadium, fand sich nichts, was stört, mit einer einzigen Ausnahme unter 20.000 Städten in B. Das ist der übliche Fall „erst ohne Symptome, dann krank“.
- **Mit realistischen Sterberaten** (COVID-19, Cholera, typhusähnlich) blieb alles stabil, in allen drei Fassungen. Todesfälle ändern dort die Zahlen (Größe der Bevölkerung, Abstand und Dämpfung der Wellen), nicht das Einpendeln.
- **Anders als bei einem Stadium:** Für SIRS steht im Repo auch Fassung C ohne Bedingung (`todesfaelle-anteil/SATZ.md`). Mit zwei Stadien gilt das nicht mehr.

**Empfehlung (Abschnitt 8):** Kein eigenes großes Vorhaben. Die lokale Aussage in Fassung I ist kurz und könnte den Netzsatz ergänzen. Der volle Satz ist ein lohnendes, aber unsicheres Beweisziel, praktisch ändert er wenig.

## 2. Modell und warum diese Hauptfassung

Je Stadt, in Anzahlen:

```
x' = Λ − (μ + ν) x + δ z − J          x empfänglich        J_i = x_i Σ_j (WA_ij a_j + WI_ij y_j)
a' = J − r a                          a erstes Stadium     r = α + κ + μ + d_a
y' = α a − ρ y                        y zweites Stadium    ρ = γ + μ + d_y
z' = κ a + γ y + ν x − e z            z immun              e = δ + μ + η
```

d_a, d_y, η ≥ 0 sind zusätzliche Sterberaten. Ohne sie ist es der Netzsatz (dort Anteile, die Stadtgröße ist im Gleichgewicht).

Beim Netzsatz ist die Stadtgröße fest. Mit Todesfällen muss man festlegen, woher neue Menschen kommen und ob doppelt so viele Menschen doppelt so viele Kontakte bedeuten. Fassung I ist die Hauptfassung, weil

1. für ein Stadium genau dort der Satz mit Todesfällen ohne Zusatzbedingung im Repo steht (`todesfaelle/SATZ.md`, Satz 1, behauptet),
2. R0 dort klar definiert ist und
3. alles linear in J ist, was die Methode des Netzsatzes braucht.

**Nachteil:** Kontakte wachsen dort mit der Bevölkerungsgröße. Für Krankheiten des Menschen gilt Fassung C oder B oft als natürlicher. Darum sind beide mitgerechnet. Die vierte Fassung (Geburten nach Bevölkerung, Ansteckung nach Anzahl) scheitert schon mit einem Stadium (`todesfaelle/SATZ.md`, Abschnitt 6).

**Kein Trick macht daraus den alten Satz.** Mit Todesfällen ist die Stadtgröße nicht mehr fest, das System hat je Stadt vier freie Größen statt drei. Eine Umrechnung auf den Netzsatz habe ich nicht gefunden.

## 3. Was schon bekannt ist

**Einen Satz über alle Verläufe für zwei Stadien, Immunitätsverlust und Todesfälle im Netz habe ich nicht gefunden, auch nicht in Lean. Auch für eine Stadt fand ich keinen ohne Zusatzbedingung.**

| Quelle | Was dort steht | Gelesen |
|---|---|---|
| [Avram, Adenane, Halanay 2022](https://doi.org/10.3390/sym14050995), arXiv 2205.03700 | Unser Modell I für **eine** Stadt („FA“, Gleichung 2.15). Lokale Stabilität dort vermutet. Zur globalen: „the hardest issue“, nur durch Rechnungen gezeigt | die einschlägigen Seiten |
| [Essak, Boukanjime 2023](https://doi.org/10.1016/j.nonrwa.2023.103887) | Eine Stadt, zwei Stadien, Impfung, Todesfälle, Behandlung. R0 > 1 mit Immunitätsverlust nur „under certain conditions“ | (nicht im Volltext gelesen) |
| [Li, Wang u. a. 2026](https://doi.org/10.1007/s12190-026-02864-2) | Netz, **ein** Stadium, Todesfälle. Alle Verläufe bei R0 > 1 nur für die Fassung ohne Todesfälle | (nicht im Volltext gelesen) |
| [Ottaviano, Sensi, Sottile 2023](https://doi.org/10.1002/mma.9303), arXiv 2202.02993 | Netz, zwei Stadien, keine Todesfälle durch die Krankheit | in Teilen |
| [Britton, Ouédraogo 2018](https://doi.org/10.1016/j.mbs.2017.11.006), arXiv 1703.09581 | Fassung B für eine Stadt, erstes Stadium nicht ansteckend, Tod nur im zweiten. Eindeutig und global stabil nur vermutet. Passt zu unserem Befund in B | arXiv-Fassung |
| [Gumel 2012](https://doi.org/10.1016/j.jmaa.2012.04.077) | Todesfälle plus Ansteckung nach Anteil gelten als bekannte Ursache dafür, dass eine Infektion auch bei R0 < 1 bleiben kann. Die Erscheinung in B ist also **nicht neu** | (nicht im Volltext gelesen, nach Suchauszug) |
| Razvan 2001, arXiv math/0101051 | Mehrere Gleichgewichte in Anteilen schon bei einem Stadium, dort durch Ansteckung von außen | ja |

**Lean, fremde Repos** (Aussagen gelesen, nichts übersetzt oder nachgeprüft):

- [sntntHb/hlth-20760-sir-ph-epidemic-lean4](https://github.com/sntntHb/hlth-20760-sir-ph-epidemic-lean4) (letzter Commit 23.12.2026): **lokale** Stabilität (Hurwitz-Kriterium) von Modell I für **eine** Stadt mit Todesfällen, für alle Raten. Kein Netz, keine Aussage über alle Verläufe. Der Fall einer Stadt aus Abschnitt 4 ist damit dort vorhanden.
- [bigdog69-lab, Commit a679fb5](https://github.com/bigdog69-lab/left-to-solve-biology/blob/a679fb5669446dd307d0e0d156aaabdb03e373df/proofs/ross-macdonald-waning-immunity-global-stability.lean) (16.12.2026): Malaria-Modell nach Ross und Macdonald mit fester Zuwanderung, Ansteckung nach Anzahl, Immunitätsverlust und **Todesfällen durch die Krankheit**. Alle Verläufe mit positivem Start laufen bei R0 > 1 ins Gleichgewicht, für alle Raten. Das ist ein Netz aus zwei Gruppen (Menschen, Mücken) in Fassung I, aber mit **einem** ansteckenden Stadium je Gruppe und ohne Impfung. Hinweis des Koordinators, Aussage an der Quelle nachgelesen, mehr dazu in Pull Request 183. Es stützt die Erwartung für Fassung I und nimmt nichts vom Fall mit zwei Stadien vorweg.
- atlas-lean, Pull Request 49981 (eine Stadt, ein Stadium, Todesfälle): nur ausgesprochen. `lefttosolve-bio`: zwei Stadien nur ohne Todesfälle. Die GitHub-Suche nach weiteren Lean-Repos fand nichts Einschlägiges.

**Lücken der Suche:** Essak und Boukanjime sowie Li, Wang u. a. kenne ich nur aus Zusammenfassung und Auszügen. „Nicht gefunden“ heißt nicht „gibt es nicht“.

## 4. Was sich in Fassung I kurz beweisen lässt (behauptet)

**Aussage L.** Alle vier Gruppen dürfen beliebige positive Sterberaten haben, in jeder Stadt andere. Das Netz sei unzerlegbar und R0 > 1. Dann gibt es genau ein Gleichgewicht mit Infektion, und es ist stabil gegen kleine Störungen.

*Bezeichnungen.* G(λ) = N/(R·D) mit R = (λ + r)(λ + ρ), N = (λ + e)R − δ(κ(λ + ρ) + αγ), D = (λ + μ + ν)(λ + e) − δν. G beschreibt, wie x auf J antwortet.

*Eindeutigkeit.* Im Gleichgewicht ist x = X − G(0)J. Es gilt X > 0 und G(0) > 0, weil κρ + αγ < rρ, δ < e und D(0) > 0 ist. Bei Ansteckungsdruck f ist also J = Xf/(1 + G(0)f), streng wachsend und streng konkav. a und y sind Vielfache von J. Der Ansteckungsdruck ist damit Fixpunkt einer wachsenden, streng sublinearen Abbildung, und die hat bei R0 > 1 genau einen positiven Fixpunkt (wie in `erweiterung/SATZ.md`, Abschnitt 5).

*Stabilität.* Angenommen, eine Störung wächst wie e^{λt} mit Re λ ≥ 0. Dächer sind Abweichungen relativ zum Gleichgewicht, f der Ansteckungsdruck, F sein Wert im Gleichgewicht.

1. Aus den Gleichungen folgt â = f̂ · r/(λ + r + F·P(λ)) mit P = (λ + r)G(λ).
2. Re P(iω) > 0 für alle ω. Der Zähler ist ein Polynom in ω², dessen Koeffizienten in den Raten nur positive Glieder haben (37, 52, 14 und 1 Glied, exakt in `phase.py`). Weil P für große λ gegen 1 geht und rechts keine Pole hat, ist Re P > 0 für alle Re λ ≥ 0.
3. Also ist |λ + r + FP| > r und damit |â| < |f̂|, sobald f̂ ≠ 0 ist. Außerdem ist |ŷ| = |ρ/(λ + ρ)|·|â| ≤ |â|.
4. f̂ einer Stadt ist ein gewichtetes Mittel der â und ŷ aller Städte. In der Stadt mit dem größten |f̂| ist das ein Widerspruch, außer alle f̂ sind null. Dann sind auch â, ŷ und wegen D(λ) ≠ 0 auch x̂, ẑ null. ∎

**Aussage A.** Ist η = 0 (Immune sterben nicht zusätzlich) und R0 ≤ 1, dann stirbt die Infektion aus. Grund: N' ≤ Λ − μN, also N ≤ Λ/μ und dann x ≤ Λ(μ + δ)/(μ(μ + ν + δ)) = x-Wert ohne Infektion, jeweils im Grenzwert. Damit fällt die übliche gewichtete Summe der Infizierten, bei R0 = 1 mit LaSalle. Für η > 0 greift diese Abschätzung nicht.

**Aussage 0.** Bei lebenslanger Immunität (δ = 0) wirkt z nicht zurück. Dann trägt die klassische Funktion mit x − x* ln x, a − a* ln a und y − y* ln y für alle Todesraten. Das ist vermutlich seit Langem bekannt.

**Skizze, vermutet:** Aus dem Netzsatz und Aussage L sollte mit einem Störungsargument folgen: Zu jedem Netz mit R0 > 1 gibt es eine Schranke, unter der Todesraten das Einpendeln nicht stören. Die Schranke bliebe ohne Zahl. Nicht ausgeführt.

## 5. Was man in Fassung I sieht

Die Methode des Netzsatzes braucht je Stadt eine Funktion, die höchstens so schnell wächst, wie der Druck von außen erlaubt. Es kann sie nur geben, wenn eine Größe C bei jedem periodischen Druck von außen ≥ 0 ist (`storage.py`). C < 0 würde die Methode ausschließen und, wie in Eintrag 1, ein Gegenbeispiel in großen Netzen nahelegen.

| Suchlauf | Ohne Todesfälle | Todesfälle d_a, d_y ≥ 0 | dazu η ≥ 0 | Kontrolle: Empfängliche sterben viel häufiger |
|---|---|---|---|---|
| `storage.py`, je 1000 Städte: C < 0 | 0 | 0 | 0 | **429**, bis −2,4 |
| `joint.py`, je 200 Läufe, Raten mitgesucht: Verhältnis über 1 | 0 | 0 | 0 | **75**, bis 9,8 |

- `storage.py` trifft auch das bekannte Beispiel aus Eintrag 1 (0,984 und 2,359, erwartet 0,98 und 2,36).
- Größte Verhältnisse ohne Verletzung: 0,9997 und 0,9998. Die 1 wird im Grenzfall schwachen Drucks immer erreicht, auch ohne Todesfälle. Todesfälle machen es also nicht sichtbar schlechter.
- `network.py`: 4000 Netze mit 1 bis 6 Städten, kein Eigenwert mit positivem Realteil. 400 simulierte Netze, alle am Ende im Gleichgewicht. Kleine Zufallsnetze sind aber ein schwacher Test, siehe Abschnitt 6.
- `local.py`: 100.000 Städte ohne Verletzung, Kontrolle mit drei Immunstufen 1662 von 20.000.

**Ohne Ordnung der Sterberaten** (Empfängliche sterben am häufigsten) ist ein Satz über alle Verläufe nicht zu erwarten, siehe Kontrolle und Eintrag 1. Ein Gegenbeispiel mit zwei Stadien habe ich nicht gebaut.

## 6. Was in den Fassungen mit Anteilen schiefgeht

**Fassung C, dauerhafte Welle** (`examples.py`). Einbahn-Ring aus gleichen Städten, nur das zweite Stadium steckt an. Raten: μ = 0,05, δ = 30, α = 0,02, κ = 0,1, γ = 9, d_a = 30, d_y = 0,5, ν = 0. Das Gleichgewicht ist ab 10 Städten instabil. Bei 60 Städten schwankt y auf Dauer zwischen dem 0,31-Fachen und dem 3,73-Fachen des Gleichgewichts. Im ersten Stadium sterben dabei über 99 %.

**Fassung B, zwei Gleichgewichte unter der Schwelle** (`examples.py`). Eine Stadt, nur das zweite Stadium steckt an, μ = 0,02, Geburtenrate 0,05, δ = 20, α = 0,2, γ = 0,05, d_a = 20, sonst 0. Bei der Schwellenzahl 0,52 stirbt die Infektion aus, wenn sie klein startet. Startet sie etwas größer, bleibt sie: Am Ende sind 97 % im zweiten Stadium, und die Bevölkerung schrumpft.
*Warum:* Sterben viele, schrumpft die Bevölkerung, und der Anteil der lange Ansteckenden wächst von selbst.
*Von Hand hergeleitete Regel* für ν = 0 (behauptet), s ist der Anteil der Ansteckungen durch das zweite Stadium, r, ρ, e mit der Geburtenrate b statt μ:

```
(d_a + d_y α/ρ)(1/r + s/ρ) > 1 + α/ρ + (κ + γα/ρ)/e
```

Das Vorzeichen stimmt in 2994 von 3000 Zufallsstädten mit der Rechnung überein, die übrigen 6 liegen auf 10⁻⁶ genau an der Grenze.

**Wie extrem muss es sein?**

- 20.000 Städte je Fall (`shares.py`), Raten über dreieinhalb Zehnerpotenzen. Gezählt: Antwort auf den Druck größer als 1.

| | keine Todesfälle | nur im zweiten Stadium | gleich in beiden | nur im ersten |
|---|---|---|---|---|
| C | 0 | 0 | 273 | 226 |
| B | 0 | 1 | 1336 | 1950 |

- `lethality.py` (Fassung C): Dauert das zweite Stadium höchstens zehnmal so lang wie das erste und die Immunität mindestens zehnmal so lang, war unter den geprüften Werten (2, 10, 50 und 97 % Tod im ersten Stadium) nur 97 % schlimm genug. Dauert das zweite Stadium hundertmal so lang, reichten 50 %. Bei tausendmal so langem zweitem Stadium wurde die Grenze schon bei 2 % knapp überschritten (1,005).
- Heikel ist also das Muster **„tödliche akute Krankheit, danach wenige sehr lange ansteckende Dauerausscheider, die fast alle Ansteckungen verursachen“**. Beispiel in B: 15 % Tod, 3 % Dauerausscheider auf Lebenszeit, Immunität ein Jahr, alle Ansteckungen durch sie: Infektion möglich ab Schwellenzahl 0,67. Verursachen sie nur 30 % der Ansteckungen, hält die Immunität zehn Jahre oder sterben nur 1 %, verschwindet der Effekt.

## 7. Realistische Sterberaten

Sterberisiken aus den Quellen, **alles andere von mir gesetzt** (Dauern, Anteil der Kranken, Immunität ein Jahr, Impfrate 0,1 im Jahr, Lebenserwartung 70 Jahre) und an nichts angepasst. Eine Stadt, R0 = 3, Fassung I, ohne Jahreszeiten (`realistic.py`, dort auch R0 = 1,5 und 10).

| Beispiel | Sterberisiko | Quelle | Bevölkerung gegenüber „ohne Krankheit“ | Wellenabstand, in Klammern ohne Todesfälle | Abklingzeit, ebenso | größte Antwort in I, C, B |
|---|---|---|---|---|---|---|
| COVID-19, Mittel vor der Impfung | 0,31 % der Infizierten | [COVID-19 Forecasting Team 2022](https://doi.org/10.1016/S0140-6736(21)02867-1) | 88 % | 0,70 (0,64) Jahre | 0,72 (0,63) Jahre | 0,965 |
| COVID-19, 90 Jahre alt | 20,3 % der Infizierten | dieselbe | 37 % | 2,53 (0,64) | 1,91 (0,63) | 0,993 |
| Cholera, behandelt | 1 % der Kranken | [Clemens u. a. 2017](https://doi.org/10.1016/S0140-6736(17)30559-7): „much less than 1%“ | 90 % | 0,57 (0,53) | 0,62 (0,56) | 0,978 |
| Cholera, unbehandelt | 50 % der Kranken | dieselbe: „more than 50%“ | 39 % | 1,65 (0,53) | 1,61 (0,56) | 0,994 |
| typhusähnlich, 3 % Dauerausscheider | 2,5 % im ersten Stadium | [Pieters u. a. 2018](https://doi.org/10.1093/cid/ciy190) | 71 % | keine Wellen | 37 (70) Jahre | 0,927 |

Alle Werte liegen unter 1, dann ist nach dem Argument aus Abschnitt 4 kein Netz aus solchen Städten bei diesem Ansteckungsdruck instabil. In B gab es bei diesen Raten auch keine Infektion unter der Schwelle. Die Quellen habe ich nur in der Zusammenfassung gelesen (über PubMed).

**Vorsicht beim Ablesen:** Die Bevölkerungszahlen sind keine Vorhersage. Im Modell trägt jede erneute Ansteckung dasselbe Sterberisiko, und man steckt sich etwa jährlich an. Beides übertreibt die Verluste stark.

## 8. Welche Aussage wäre erreichbar, und lohnt sie sich?

| Ziel | Aussicht | Nutzen |
|---|---|---|
| **1.** Aussagen L und A: genau ein Gleichgewicht, lokal stabil, Aussterben bei R0 ≤ 1, Fassung I | **hoch**, Handbeweis liegt kurz vor, auch für Lean geeignet | ergänzt den Netzsatz. Für eine Stadt ist der lokale Teil anderswo schon in Lean |
| **2.** „Netzsatz mit Todesfällen“: R0 > 1, Fassung I, d_a, d_y, η ≥ 0, alle Verläufe | **offen**. Die Rechnungen sprechen für die Aussage. Es braucht eine neue Funktion je Stadt, die auch von der Stadtgröße abhängt. Für ein Stadium gelang das, für zwei Stadien ohne Todesfälle war es schon aufwendig | mathematisch die stärkste Aussage, würde für eine Stadt die offene Frage bei Avram u. a. mit beantworten |
| **3.** Gegenbeispiele in C und B streng beweisen | **gut** für B (eine Stadt, Gleichungen für Gleichgewichte), mittel für C | zeigt die Grenze, die Erscheinung in B ist aber im Grundsatz bekannt |

**Meine Empfehlung:** Ziel 1 mitnehmen, wenn der Netzsatz ohnehin noch einmal angefasst wird. Ziel 2 nur, wenn du ausdrücklich ein weiteres Beweisziel willst. Für die Praxis bringt es wenig: Bei üblichen Sterberaten sagt schon die Rechnung dasselbe, und die Fassung mit Ansteckung nach Anteil, die für Menschen oft besser passt, ist im allgemeinen Fall falsch. Ein vernünftiges Ziel dort wäre „Tod nur im zweiten Stadium“. Dazu fand sich in C kein Widerspruch.

## 9. Nachrechnen

`sh run_all.sh`, etwa 5 Minuten auf 4 Kernen, Ausgaben in `results/`. Braucht numpy, scipy, sympy.

| Programm | Inhalt | Kontrolle |
|---|---|---|
| `phase.py` | Vorzeichen in Abschnitt 4, exakt | falsches Vorzeichen gibt negative Glieder |
| `local.py` | kleine Störungen, Fassung I | drei Immunstufen |
| `storage.py`, `joint.py` | große Störungen, Fassung I | Empfängliche sterben am häufigsten, dazu das Beispiel aus Eintrag 1 |
| `network.py` | Eigenwerte und Simulationen, alle Fassungen | **keine eigene** |
| `shares.py`, `lethality.py` | kleine Störungen in C und B | der Fall ohne Todesfälle darf nichts melden |
| `examples.py` | die zwei Beispiele aus Abschnitt 6, Gleichungen dort neu hingeschrieben, dazu die Regel | Simulation und Eigenwerte gegen `shares.py` |
| `realistic.py` | Abschnitt 7 | keine |

## 10. Schwache Stellen

1. Abschnitt 4 hat niemand gegengelesen. Am ehesten zu prüfen: Schritt 2 (Übergang von der Achse in die rechte Halbebene) und Aussage A bei R0 = 1.
2. Die Suche in Abschnitt 5 schließt eine Methode aus oder nicht. Auch C ≥ 0 überall wäre noch kein Beweis des Einpendelns.
3. Die Beispiele in Abschnitt 6 sind Gleitkommarechnung, nicht streng bewiesen. In großen Netzen mit üblichen Raten habe ich C und B nicht simuliert.
4. Die Suche in `lethality.py` findet nicht immer das Maximum, es könnte also auch mildere Raten geben, die schon reichen.
