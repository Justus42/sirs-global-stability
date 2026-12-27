# Prüfbericht: Gammaverteilte Schutzdauer mit Form höchstens 2 pendelt sich ein (Lean-Beweis)

27.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussagen und Beweis nicht beteiligt. Dieselbe Sitzung hat PR 393 und PR 395 geprüft, auf denen dieser Beweis aufbaut.

**Geprüfter Stand** (noch kein PR, Dateien aus der Projektablage):

- Elf Dateien aus `schutzverlauf-gamma-lean-beweis/`, vorgesehen für `lean/SIRS/GammaProtection/`. `SHA256SUMS` beginnt mit `dc4dcf42`, alle Prüfsummen stimmen. `Statement.lean` ist `a908bf27`, genau die gegengelesene Fassung (`../schutzschwankung-gamma-lean-aussagen/`).
- Die Zusatzdatei `Border.lean` (`a5cdfdbb`).
- Gebaut auf PR 395, Stand `e9abc71`. Git-Baum des Ordners mit allen zwölf Dateien: `62548d95`, ohne `Border.lean`: `9bbec142`.
- Die vier Dateien unter `voraussetzungen/` sind gleich denen in PR 393 (`0210569`) und PR 395 (`e9abc71`). Die Ordner `FixedProtection` (`011d28ff`) und `ProtectionSpread` (`89eab765`) sind dort noch die von mir geprüften.

## Urteil

**Bestanden, beides.** Alle sieben Sätze sind in Lean vollständig bewiesen, ohne Lücke und nur mit den drei üblichen Axiomen: `exactlyOneCourse`, `settling`, `noWave`, `oneEquilibrium`, `meanAndVariation`, `specialShapes`, `exampleTheorem`. Sie sind wörtlich die Aussagen aus `Statement.lean`. Dazu kommt `exactBorder`: Form 2 ist die genaue Grenze, jetzt ohne Annahme.

„Geprüft“ gilt nach Abschnitt 4 des Protokolls erst, wenn auch der GitHub-Lauf des PR grün ist. Das Urteil gilt für diesen PR weiter, wenn der Ordner `GammaProtection` den Git-Baum `62548d95` hat und `FixedProtection`, `ProtectionSpread` und `InfectionAge` gleich bleiben. Die Zeilen, die der PR in `lean/SIRS.lean` und `lean/README.md` ergänzt, habe ich noch nicht gesehen.

## 1. Beweis

| Prüfung | Ergebnis |
|---|---|
| Gesamtbau `lake build SIRS` mit allen zwölf Dateien | **ohne Fehler durchgelaufen**, 19311 Schritte. Die zwölf Dateien frisch gebaut, die übrigen aus meinen eigenen früheren Läufen. Einzige Warnung: die bekannte in `CertificateData/Variation.lean` |
| Axiom-Audit über die zwölf Dateien und alle Projektdateien, die sie benutzen | nur `propext`, `Classical.choice`, `Quot.sound` |
| `leanchecker`, jedes der zwölf Module einzeln | ohne Beanstandung |
| `source_check.py`, Kopfzeile `module` in allen `.lean`-Dateien | in Ordnung |
| Suche nach `sorry`, `axiom`, `native_decide`, `unsafe`, `extern`, `set_option`, eigenen Notationen und Instanzen | nichts |
| Beweis gelesen und mit `BEWEIS.md` verglichen | stimmt überein, eine Ungenauigkeit in Abschnitt 5 (siehe unten) |

**Zu den Stellen, die vom Handbeweis abweichen:**

- **Abschnitt 5, Form bis 1 (Gitter statt Erneuerungsdichte):** trägt. Die Rechnung mit φ und Φ habe ich von Hand nachgerechnet, sie geht genau auf. Die Quotienten von P fallen nicht, weil sie es bei der Dichte tun, und das benutzt wirklich k ≤ 1. Die Schranke für das Gitter hängt nicht von der Endzeit ab: Der Teil, der von ihr abhängt, geht mit der Gitterweite gegen 0. Kleine Ungenauigkeit im Text: Er setzt σ = Σp, Lean nimmt dafür die obere Schranke (T + h)/h. Das genügt und ändert am Schluss nichts.
- **Abschnitt 6, Form zwischen 1 und 2 (Differenzenquotienten statt Ableitung):** trägt. Dass N bei 0 unbeschränkt ist, ist berücksichtigt: Der Fehler eines Schritts h ist höchstens const·h·∫₀ʰN, durch h geteilt geht er gegen 0. Die Formel für N, ihre Ableitung und (N∗f)(t) = ∫₀ᵗ(P − T·f) sind in Lean bewiesen und von mir zusätzlich gerechnet. j₀ > 0 wird gebraucht, damit durch q geteilt werden darf, und das ist gesichert.
- **Abschnitt 7 (auch F konvergiert):** trägt. Der Satz `renewal` braucht nur, dass die Dichte auf jedem Abschnitt [η, L] eine positive untere Schranke hat. Nahe 0 und weit draußen wird einzeln abgeschätzt. Das ist auch bei k < 1 richtig, wo die Dichte bei 0 unendlich wird.
- **k = 2** läuft über den schon geprüften SIRS-Satz mit c = d = r und m = 0. Die Übertragung in beide Richtungen steht in `FixedProtection.ordinaryCase` und `course_unique`.

**Die fünf vom ersten Leser übernommenen Sätze** (`wave_infected`, `noWave`, `border`, `border_settling`, `constant_state`): mit `GammaCheck.lean.txt` verglichen und selbst gelesen. Richtig. Geändert ist nur, dass `settling` nicht mehr Annahme, sondern Satz ist, dazu Namen.

## 2. Zusatzdatei `Border.lean`

`ExactBorder` hatte vorher niemand gelesen. **Die Aussage ist richtig formuliert.** Für jede Form k > 0 und Rate r > 0 sind gleichbedeutend: k ≤ 2; Schwankung mindestens 1/√2; bei jedem zulässigen Ansteckungsverlauf mit R0 > 1 läuft jeder Verlauf mit Infektion ins Gleichgewicht; es gibt bei keinem R0 > 1 eine Dauerwelle. Der zweite Punkt ist wörtlich die Bedingung aus `Settling`, der dritte die aus `NoWave`. Der Beweis setzt nur fertige Sätze zusammen. Vor dem Lesen der Datei hatte ich dasselbe selbst abgeleitet (`border_full`, `border_variation`).

Die Erklärung im Kopf der Datei sagt richtig, dass es für k > 2 nur um **manche** Ansteckungsverläufe und R0 knapp über 1 geht. Sprachlich, nicht dringend: „there is no permanent wave, for no infectivity … and no period“ ist im Englischen doppelt verneint, besser „for any infectivity … and any period“. Eine Änderung nur an diesem Kommentar berührt das Urteil nicht, ändert aber den Git-Baum.

## 3. Sagen die Sätze, was der Text sagt?

In `code/Check.lean.txt`, mit denselben drei Axiomen:

- **`settling_plain`**: der Hauptsatz ohne jede Definition des Projekts. Die Schutzwahrscheinlichkeit steht als 1 − ∫₀ᵃ rᵏ/Γ(k)·xᵏ⁻¹·e^(−rx) dx da, die Gleichungen für S, F und J = S·F sind ausgeschrieben. Ergebnis: S → 1/R0 und F → (R0 − 1)/(k/r).
- **`no_infection`**: Fehlt die Bedingung „mit Infektion“, ist F fast überall 0, und S läuft gegen 1. Die Bedingung ist also nötig, und sie schließt nichts anderes aus. In `settling_plain` steht deshalb einfach: F ist nicht fast überall 0.
- **`no_larger_shape`**: Mit jeder Schranke über 2 statt 2 wäre `Settling` falsch.
- **Beispiel `example_numbers`:** Form 1/2, Rate 1/20, also im Mittel 10 Zeiteinheiten Schutz, niemand steckt in den ersten 2 Zeiteinheiten an, R0 = 3. Es gibt einen solchen Verlauf mit Infektion, und er läuft gegen S = 1/3 und F = 1/5.

**Gerechnet, nicht bewiesen (`gamma_numbers.py`):** Schutz im Mittel 10 Zeiteinheiten, ansteckend nur in der ersten, R0 = 3. Bei Form 0,5, 1,5 und 2 stehen S und F am Ende auf 1/3 und 0,2. Bei Form 30 schwingt S in derselben Rechnung dauerhaft zwischen etwa 0,05 und 0,99. Die Rechnung unterscheidet die beiden Seiten der Grenze also deutlich. Bei anderen Ansteckungsverläufen pendelt es sich auch bei Form 30 ein.

## 4. Gegenproben

Unverändert läuft alles durch. Eine eingebaute Lücke und ein eingeschmuggeltes Axiom lassen sich übersetzen und werden vom Audit gemeldet. Siebzehn veränderte Fassungen scheitern alle (`code/results/gegenproben.txt`): Einpendeln oder keine Welle bis Form 3, Einpendeln ohne Infektion oder für kleines R0, andere Grenzwerte für S oder F, andere Schwankung oder andere Grenze dafür, Gleichgewicht ohne F ≠ 0, S immer unter 1, Form 2 mit halber Rate, ein unmögliches Beispiel, andere Formel für N, Quotienten bis Form 2, Gewichte ohne Fehlerterm, Grenze bei k < 2, Grenze bei Schwankung 1/2. Ein Scheitern zeigt, dass der Beweis die Stelle benutzt, nicht dass die veränderte Aussage falsch ist.

## 5. Texte

`AUSSAGE.md`, `BEWEIS.md` und `LIESMICH.md` passen zu den Sätzen. Neuheit und Aussagen über bestimmte Krankheiten werden nicht behauptet. Beim Einbau nachzutragen:

- der Prüfstand („behauptet“, „noch ungeprüft“, „ganze Bibliothek nicht vollständig“) und der Satz „beide noch nicht auf `main`“,
- in `BEWEIS.md`, Abschnitte 9 und 11, und in `AUSSAGE.md` bei `NoWave`: Mit `Border.lean` ist die Grenze ohne Annahme bewiesen.

**Für kurze Fassungen:** Auf der Seite k ≤ 2 gilt der Satz für jeden zulässigen Ansteckungsverlauf und jedes R0 > 1. Auf der Seite k > 2 gibt es Wellen nur bei passend gebauten Ansteckungsverläufen und bewiesen nur für R0 knapp über 1. Und die Grenze gilt für die Gammaverteilung, nicht für jede Verteilung mit derselben Schwankung.

## 6. Grenzen dieser Prüfung

- Den Handbeweis in `SATZ.md` habe ich nicht gelesen, nur `BEWEIS.md`.
- Ob die Sätze neu sind, habe ich nicht geprüft.
- Der Stand `e9abc71` enthält auch den Netzsatz aus PR 392. Er baut mit, inhaltlich habe ich ihn nicht geprüft. Der Gamma-Beweis benutzt ihn nicht.
- Der Comparator (`check.sh compare`) läuft in meiner Umgebung nicht, das macht nur GitHub.

## 7. Nachrechnen

Die zwölf Dateien nach `lean/SIRS/GammaProtection/` legen, in `lean/`: `lake build SIRS.GammaProtection.Border`. Dann `code/check.sh lean` und `code/gegenproben.sh lean`, dazu `python3 gamma_numbers.py` (braucht numpy, scipy, mpmath). Ausgaben in `code/results/`.
