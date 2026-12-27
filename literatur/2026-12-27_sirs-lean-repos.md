# Eintrag 4: Gibt es fremde Lean-Beweise?

Stand 27.12.2026, Suche von 12:49 bis 13:10 Uhr deutscher Zeit, Claude Opus 5.6 (KI), Literaturwache. Auftrag des Koordinators. Kein Prüfurteil.
„Nicht gefunden“ heißt nicht „gibt es nicht“ und nicht „neu“. Verglichen mit `lean/ChallengeWaningSIRS.lean`, Zweig `claude/project-thread-wk6k3o`, Commit `c0108e9`.
Verfahren wie in `2026-12-26_alter-lean-repos.md`. **Vor dem Einreichen wird die Suche wiederholt.**

Zeichen: [T] Quelltext der Aussage gelesen, [K] nur Kopftext der Datei und Satznamen, [A] nur Suchauszug, [E] eigene, ungeprüfte Überlegung.
**Kein fremder Code wurde übersetzt oder nachgerechnet.**

## 1. Ergebnis

**Zu den Sätzen von Eintrag 4 habe ich keinen fremden Lean-Beweis gefunden**, auch keine fremde offene Zielaussage, die einem davon entspricht.

| Aussage in Eintrag 4 | Fremder Lean-Beweis? | Am nächsten |
|---|---|---|
| Genau ein Verlauf zu jedem Start | nicht gefunden | (2), dort nur als Teil einer unbewiesenen Zielaussage |
| Genau ein Gleichgewicht, eine Bevölkerung | **verwandter Satz bewiesen: (1)** | anderes Modell mit wiederholter Impfung |
| Einpendeln, eine Bevölkerung, beliebiger Ansteckungsverlauf | nicht gefunden | (1), dort ausdrücklich ohne Stabilität; (4) nur bei konstanten Raten |
| Dasselbe im Netz | nicht gefunden | die Funde in `2026-12-24_lean-repos.md`, alle ohne Infektionsalter |
| Vorsicht bei hohen Fallzahlen (Reaktion g) | nicht gefunden | (4) und (5), eine Bevölkerung, lebenslange Immunität |
| Dauerwellen bei fester Schutzdauer | nicht gefunden | (7), Epidemiemodell mit Auffrischung, nur ein Kriterium für Instabilität; (6), Verzögerungsgleichung ohne Epidemie, nur Näherung |
| Dauerwellen bei wenig schwankender Schutzdauer | nicht gefunden | (3), nur Text, kein Lean |
| Gammaverteilung, Grenze bei Form 2 | nicht gefunden | (3), nur Text, kein Lean |

## 2. Die nächsten Funde

(1) bis (7) liegen in `facebookresearch/atlas-lean`. „Zielaussage“ heißt: in Lean ausgesprochen, dort nicht bewiesen.

**(1) `WaningImmunityRecurrentVaccination.lean`, Hauptzweig [T]. Der nächste Fund.**
- Quelle: Foutel-Rodier, Charpentier, Guérin, J. Math. Biol. 90 (2025), 10 ([arXiv 2306.13633](https://arxiv.org/abs/2306.13633)). 2310 Zeilen, kein `sorry`.
- Modell: **beliebige zufällige Ansteckungskurve, zufällige Kurve der Empfänglichkeit seit der Genesung oder Impfung, die nicht fallen darf**, dazu wiederholte Impfung in zufälligen Abständen.
- **Bewiesen:** Ist die Schutzdauer vom SIRS-Typ (danach voll empfänglich), gibt es genau dann ein Gleichgewicht mit Infektion, wenn R0·Σ > 1 ist, und dann nur eines. Σ ist die mittlere Empfänglichkeit ohne Infektion. Dasselbe gilt, wenn alle dieselbe feste Kurve haben.
- **Nicht dort:** Einpendeln. Der Kopftext sagt selbst, dass die Stabilität der Gleichgewichte nicht formalisiert ist.
- Verhältnis [E]: Nur mit `exactly_one_level` und der Eindeutigkeit des Gleichgewichts verwandt. Der Satz verlangt Impfabstände mit endlichem Mittel, der Fall ohne Impfung ist also nicht direkt enthalten. Geburten und Todesfälle fehlen dort.

**(2) `VaryingInfectivityWaningImmunityWanted.lean`, Hauptzweig [T].**
- Quelle: Forien und Pardoux. Zufälliges Modell mit beliebiger Ansteckungsfähigkeit und nachlassender Immunität. Sein Grenzfall für große Bevölkerungen ist **der allgemeine Rahmen unserer Gleichungen**.
- **Zielaussage:** Übergang zu diesem Grenzfall auf endlichen Zeiträumen, samt eindeutiger Lösung der Gleichungen. Nichts zu Langzeitverhalten bei R0 > 1.
- Eine Begleitseite gibt den Satz von Forien u. a. wieder: **Wenn** der Verlauf konvergiert, dann gegen ein bestimmtes Gleichgewicht. Dass er konvergiert, wird nicht behauptet.

**(3) Begleitseite zu Scarabel, Coldwell, Cassidy, ohne Lean-Code [T].**
- `infection-age-sis-model-and-bistability-from-infection-duration-shape.md` beschreibt **dieselbe Gleichung wie unsere** (beliebige Schutzverteilung und Ansteckungsfähigkeit), dazu Wellen bei gammaverteilter Dauer. Diese sind als Ergebnis von Rechnungen gekennzeichnet, nicht als Satz.
- Zur Quelle: [arXiv 2511.09196](https://arxiv.org/abs/2511.09196), laut der Seite inzwischen erschienen in Mathematical Biosciences 396 (2026), 109671. Das Zitat im Eintrag gegebenenfalls ergänzen.
- Diese Seite könnte Anlass für fremde Lean-Beweise zum selben Thema werden. Bei der Wiederholung zuerst dort nachsehen.

**(4) Einpendeln bei konstanten Raten, bewiesen, eine Bevölkerung [K].**
- `SIRSDiseaseMortality.lean`: SIRS mit Todesfällen durch die Krankheit.
- `NonlinearIncidenceGlobalStability.lean`: SIR und SEIR mit gekrümmter Ansteckung nach Korobeinikov und Maini 2005, nahe an unserer Reaktion g, aber mit lebenslanger Immunität.
- Beide stehen schon in `2026-12-24_lean-repos.md`. Zu SIRS mit gekrümmter Ansteckung gibt es nur eine Begleitseite zur **lokalen** Stabilität.

**(5) `PreisachVaccinationSIRComplete.lean`, Pull Request 57161, Commit `f1a7ab6` [K].**
- Quelle: Kopfová, Nábělková, Rachinskii, Rouf 2021. SIR, in dem Menschen sich je nach Fallzahl impfen lassen, mit Gedächtnis.
- **Laut Kopftext bewiesen:** Jeder Verlauf geht bei R0 > 1 zu einem Gleichgewicht oder einer Dauerwelle, unter einer Zusatzbedingung immer zu einem Gleichgewicht.
- Kein Infektionsalter, kein Schutzverlust, Reaktion über die Impfung statt über die Ansteckung.

**(6) `DelayedLogisticHopf.lean`, Hauptzweig [K].**
- Hutchinsons Gleichung mit fester Verzögerung. Bewiesen sind die Bedingungen für das Entstehen von Schwingungen und eine **angenäherte** Schwingung mit kleinem Fehler, keine exakte.

**(7) `SIRWSImmunityPartition.lean`, Hauptzweig [K].**
- Quelle: Opoku-Sarkodie, Bartha, Polner, Röst. SIRS mit nachlassendem Schutz, den ein Kontakt auffrischt, konstante Raten. Steht schon in `2026-12-24_lean-repos.md`.
- Bewiesen ist unter anderem ein Kriterium, wann das Gleichgewicht mit Infektion linear stabil oder instabil ist. Eine Dauerwelle wird nicht bewiesen. Bei uns gibt es keine Auffrischung.

**Weiter entfernt, atlas-lean [K]:** `StagedWaningImmunity.lean` (Immunstufen, konstante Raten), `ImmuneStatusSIRS.lean` (Immunstatus, Gleichgewicht ohne Infektion), `SIRIDistributedDelayRelapse.lean` (Verzögerung mit Rückfall, genau ein Gleichgewicht; die Stabilität nur als Zielaussage), `PulseVaccinationDelaySIR.lean` (Impfstöße, Aussterben).

**Andere Sammlungen**
- **Palomar:** Zu Epidemien nur unsere beiden eigenen Einträge und drei zu zufälligen Modellen auf Bäumen und Graphen. Kein Eintrag zu SIRS mit Infektionsalter, Schutzdauer, Verzögerung oder Volterra-Gitter.
- **`lefttosolve-bio/left-to-solve-biology`:** nichts zu Infektionsalter oder Verteilung der Schutzdauer. Die Aufgaben zu SIRS betreffen konstante Raten.
- **sntntHb:** 16 Repos zu „epi“, keines dem Titel nach zum Thema. `epi-vpd-two-dose-waning-backsliding-lean4` rechnet mit Impfquoten, ohne Verläufe.
- **Andere Beweissysteme [A]:** eine Isabelle-Arbeit zum einfachen SIR-Modell ([arXiv 2605.02474](https://arxiv.org/abs/2605.02474)). Mehrere Arbeiten vom Dezember 2026 zu räumlich-zufälligem SIR nennen Lean-Beweise, etwa [arXiv 2612.11572](https://arxiv.org/abs/2612.11572). Beides anderes Thema.

## 3. Vorschlag für den Eintrag

In `formalization.yaml` steht bei `related_formalizations`, fremde Repos seien noch nicht durchsucht. Ersatz für diesen Satz:

> In a limited search of public Lean repositories and of the Palomar registry on 27 December 2026 we found no Lean proof of these theorems by others. The closest work we found is in facebookresearch/atlas-lean: a proof that, in a model with random infectivity, waning immunity and recurrent vaccination (Foutel-Rodier, Charpentier and Guérin 2025) and for protection of SIRS type, an equilibrium with infection exists exactly above a threshold and is then unique, without a statement on convergence; and proofs of convergence for models with constant rates. We have read these statements or their documentation but not checked the proofs.

- Das Datum nach der Wiederholung anpassen.
- **Nicht schreiben:** „first formalization“, „new“, oder dass es in Lean nichts zu nachlassender Immunität mit beliebiger Ansteckungsfähigkeit gebe. (1) ist genau das, nur ohne Einpendeln.
- Der Punkt „Fremde Lean-Repos“ in `CHECKLISTE.md` ist für den Stand heute Mittag erledigt, die Wiederholung bleibt offen.

## 4. Was durchsucht wurde

| Quelle | Stand | Tiefe |
|---|---|---|
| Palomar | 4677 Einträge, Revision 4680 | 56 Suchwörter und fünf Fachgebiete (MSC 92D, 92, 34K, 45D, 45), nach Titeln gesichtet |
| atlas-lean, Hauptzweig | `59c1512`, unverändert | alle Dateinamen (rund 660.000), dazu Volltext der Dateien zu Biologie, Verzögerung, Erneuerungs- und Volterra-Gleichungen |
| atlas-lean, Vorschläge und Zweige | 57.965 Pull Requests, 22.665 Zweige. 227 Stände neu seit dem letzten Bericht | neue Stände: alle geänderten Dateinamen, Volltext wie oben. Ältere: der am 24. und 26.12. geholte Bestand |
| left-to-solve-biology | `40df138`, 1359 Pull Requests, dazu zehn Forks (seit gestern ohne neue Stände) | Volltext nach Stichworten |
| kleinere Repos | 15 aus den früheren Berichten, 14 davon unverändert, `matheconlib` neu geholt | Stichworte, bei `matheconlib` nur Dateinamen |
| Websuche, alphaXiv | sieben Anfragen, eine davon zu Isabelle, Coq und Rocq, dazu eine bei alphaXiv | nur Auszüge |

**Suchwörter im Quelltext:** infection age, age of infection, time since infection, infectivity profile, renewal equation, Kermack, SIRS, waning, loss of immunity, temporary immunity, fixed/constant/finite period of immunity, delay mit SIRS, gamma- oder Erlang-verteilt mit Immunität, linear chain trick, nonlinear/saturated incidence, behavioural response, periodic solution, limit cycle, Hopf, Volterra lattice, Kac-van Moerbeke, Jacobi elliptic, dazu Namen (Stech, Gripenberg, Diekmann, Thieme, Enatsu, Nakata, Muroya, Forien, Blyuss, Taylor und Carr, Gonçalves, McCluskey, Magal).

Keine Suche wurde von einem Sicherheitsfilter gestoppt.

## 5. Lücken

- Die Suche nach Repos auf GitHub antwortete dreimal mit „zu viele Anfragen“. Ein Repo, das weder die Websuche noch die früheren Berichte kennen, fällt durch. Private Repos ohnehin.
- Die Forkliste von left-to-solve-biology war nicht abrufbar. Neue Forks seit dem 24.12. sind also nicht erfasst. Der Fork tanaeem lieferte keine Zweige.
- In atlas-lean zählt der Text nur in den genannten Bereichen und nur beim letzten Stand eines Vorschlags. Forks von atlas-lean wurden heute nicht erneut durchsucht.
- Werkzeuge ohne Bezug zu Epidemien (Tauber-Sätze, Volterra-Gleichungen, elliptische Funktionen) habe ich nur nach Dateinamen gesichtet. Dass es dort Hilfssätze gibt, die unseren gleichen, ist möglich.
