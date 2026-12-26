# Altersstruktur: Gibt es fremde Lean-Beweise?

Stand 26.12.2026, Suche von 10:09 bis etwa 10:25 Uhr deutscher Zeit, Claude Opus 5.6. Kein Prüfurteil. „Nicht gefunden“ heißt nicht „gibt es nicht“.
Anlass: Entwurf des Palomar-Eintrags zur Altersstruktur (Pull Request 324, gelesen am Kopf `fa6d1bf`). Diese Suche ergänzt die dort in der `CHECKLISTE.md` um den Quelltext der großen Lean-Repos.

Zeichen: [T] Quelltext der Aussage gelesen, [K] nur Kopftext der Datei und Satznamen, [A] nur Suchauszug, [E] eigene, ungeprüfte Überlegung.
**Kein fremder Code wurde übersetzt oder nachgerechnet.** Ob ein fremder Beweis durchläuft, ist also nicht geprüft.

## 1. Ergebnis

1. **Zu den sieben Sätzen des Eintrags habe ich keinen fremden Lean-Beweis gefunden.** Auch keine offene Zielaussage, die einem von ihnen entspricht: weder γ ≤ 2δ noch mehrere Gleichgewichte bei SIRS mit Lebensalter.
2. **Ein Satz im Eintrag ist aber falsch und muss geändert werden.** `EXPLAINER.md` sagt, die Suche nach Beweisen zu Epidemiemodellen mit Alter in Lean habe keine fremden gefunden.
   Es gibt solche Beweise, nur zu anderen Modellen: vor allem (1) in Abschnitt 2, mit Lebensalter und trennbaren Kontakten, aber lebenslanger Immunität. Vorschlag in Abschnitt 3.
3. Okuwa, Kuniya, Tudor 1985 und El-Domas Arbeit von 2006 kommen in den durchsuchten Dateien nicht vor. Inaba nur mit anderen Arbeiten, El-Doma nur als Fundstelle zu einem Bevölkerungsmodell.

## 2. Die nächsten Funde

Alle in `facebookresearch/atlas-lean`. „Zielaussage“ heißt: in Lean ausgesprochen (`theorem_wanted`), dort nicht bewiesen.

| Nr. | Datei und Ort | Inhalt | Verhältnis zu uns |
|---|---|---|---|
| (1) | `AgeStructuredSEQIR/Model.lean` und `ReproductionNumber.lean`, Hauptzweig [T] | Kumar und Abbas 2020 (arXiv 2012.10068): Lebensalter, trennbare Kontakte k₁(a)k₂(σ), Quarantäne, **lebenslange Immunität**, Raten der Krankheit ohne Altersabhängigkeit. **Bewiesen, ohne `sorry`:** Die Gleichgewichte mit Infektion sind genau die Lösungen h > 0 von F(h) = 1, dazu R0 und eine Ungleichung für eine Lyapunov-Funktion | **Am nächsten unter den bewiesenen.** Gleicher erster Schritt wie bei uns (Zurückführung auf eine Zahl). Nichts dazu, wie viele Lösungen es gibt, kein Immunitätsverlust, kein Einpendeln |
| (2) | `AgeStructuredMalaria.lean` und `AgeStructuredMalariaWanted.lean`, Hauptzweig [T] | Djaoue u. a. 2026 (arXiv 2603.15201): **SIRS beim Menschen mit Lebensalter und altersabhängigem Immunitätsverlust**, dazu Mücken. Bewiesen sind nur Hilfssätze zu Modell und R0. **Zielaussagen:** Lösbarkeit, Aussterben bei R0 ≤ 1, Instabilität ohne Infektion bei R0 > 1, genau ein Gleichgewicht mit Infektion bei R0 > 1 **ohne** Immunitätsverlust | **Am nächsten im Modell.** Mit Mücken, die unser Eintrag nicht behandelt. Der Fall mit Immunitätsverlust bei R0 > 1 ist auch als Ziel nicht ausgesprochen |
| (3) | `AgeStructuredDengueWanted.lean`, Pull Request 39449, Commit `a9fa502` [T] | Ganegoda, Götz, Wijaya 2019 (arXiv 1908.09256): Lebensalter, **keine Immunität** (SIS), konstante Genesungsrate. **Zielaussage:** bei R0 > 1 genau ein Gleichgewicht mit Infektion | Grenzfall sofortigen Immunitätsverlusts, bei uns nicht enthalten, weil δ endlich ist [E] |
| (4) | `AgeStructuredSIRFomiteWanted.lean`, Hauptzweig [T] | Kumar und Abbas 2020 (arXiv 2007.11911): SIR mit Lebensalter und Ansteckung über Gegenstände. **Zielaussage:** mindestens ein Gleichgewicht mit Infektion | lebenslange Immunität, keine Eindeutigkeit |
| (5) | `AgeStructuredSIRVaccination.lean` und `…Wanted.lean`, `AgeDependentSIRFeedbackVaccination.lean`, Hauptzweig [K] | SIR mit Lebensalter und Impfung (Colombo und Garavello 2019; Sonveaux und Winkin). Bewiesen ist bei Sonveaux und Winkin nur, dass die Impfrate nicht negativ ist | kein Immunitätsverlust, nichts zu Gleichgewichten |
| (6) | `McKendrickVonFoerster.lean`, Hauptzweig [K] | die lineare Gleichung der Alterung, Lösung entlang der Jahrgänge, **bewiesen** | Werkzeug, kein Epidemiemodell |

**Andere Bedeutung von „Alter“.** In mehreren Dateien ist es die Zeit seit Ansteckung, Genesung oder Impfung, etwa `WaningImmunityRecurrentVaccination.lean`, `TimeSinceImmunizationSIR.lean`, `ImmunityAgeReinfectionBifurcationWanted.lean` und `VaryingInfectivityWaningImmunityWanted.lean` [K].

**Endlich viele Altersgruppen** [K]: `AgeStructuredContactMatrix.lean` (Pull Request 42092) und `AgeStructuredForceOfInfectionWanted.lean` (42076) handeln von R0 bei SEIR. `ProportionateMixingSIS.lean` beweist ein eindeutiges Gleichgewicht und Einpendeln für Gruppen bei trennbaren Kontakten, aber ohne Alterung und ohne Immunität.

**Außerhalb von atlas-lean:**
- `lefttosolve-bio/left-to-solve-biology`: keine Aufgabe und kein Beweis zu Altersstruktur. Sie wird nur am Rand erwähnt, vor allem bei der Aufgabe zu Ross-Macdonald.
- `sntntHb/epi-age-structured-vaccination-metapop-lean4`, Commit `639fc7d`, 23.12.2026 [K]: zwei Altersgruppen, R0 und Reihenfolge beim Impfen. Keine Gleichgewichte mit Infektion.
- `matheconlib/matheconlib`, Pull Request 969 [A], und `cenozoic-works/rhone-theory` [K]: Altersaufbau von Bevölkerungen ohne Infektion.

## 3. Vorschlag für den Eintrag

Statt der beiden letzten Sätze des betreffenden Absatzes in `EXPLAINER.md` („A search for proofs about epidemic models with age …“ und „It did not cover …“):

> In a limited search of public Lean repositories on 26 December 2026 we found no Lean proof of these theorems. Lean work by others on epidemic models with age exists: facebookresearch/atlas-lean contains a proof that the equilibria with infection of a model with quarantine, separable mixing and lifelong immunity are the solutions of one scalar equation (Kumar and Abbas 2020), and definitions with unproved target statements for the malaria model of Djaoue et al. We have read these statements but not checked the proofs.

- In `CHECKLISTE.md` stimmt „kein fremder Beweis zu einem Epidemiemodell mit Lebensalter“ ebenfalls nicht mehr. Der Punkt „auch im Quelltext“ unter „Offen“ ist mit diesem Bericht erledigt, für den Stand heute Vormittag.
- Bei Djaoue u. a. in `formalization.yaml` kann der Hinweis auf (2) stehen, nötig ist er nicht.
- Der Abstract macht keine Aussage über fremde Lean-Beweise und braucht deshalb keine Änderung.

## 4. Was durchsucht wurde

| Quelle | Stand | Tiefe |
|---|---|---|
| atlas-lean, Hauptzweig | `59c1512`, unverändert seit 23.12. | alle Dateinamen. Volltext der Lean-Dateien in den Ordnern Biologie, Dynamik, Kontrolltheorie, gewöhnliche und partielle Differentialgleichungen und Erneuerungstheorie, bei den Zielaussagen auch ganz Analysis und Wahrscheinlichkeit |
| atlas-lean, Vorschläge und Zweige | 57.852 Pull Requests, 22.665 Zweige, jeweils letzter Stand | dieselben Ordner, zusammen 15.716 Dateifassungen. Titel der Pull Requests |
| atlas-lean, Begleitseiten | 5809 Seiten, vor allem Epidemiologie | Stichworte |
| left-to-solve-biology | `40df138`, 1310 Pull Requests, alle Zweige, dazu alle Zweige von zehn Forks | Volltext aller Text- und Lean-Dateien, 6023 Fassungen |
| kleinere Repos | acht aus den früheren Suchen (unverändert), sieben neue: vier von sntntHb, dazu `tamnd/biology-lean`, `cenozoic-works/rhone-theory`, `matheconlib` | Stichworte |
| Websuche | sieben Anfragen, auch zu Isabelle, Coq und Rocq | nur Auszüge |

**Suchwörter im Quelltext:** age-structured, age-dependent, age-specific, age distribution, age density, age class, age group, age of infection, infection age, chronological age, birth cohort, life span, McKendrick, von Foerster, Lotka renewal, separable mixing, proportionate mixing, force of infection, Okuwa, Inaba, Kuniya, El-Doma, Tudor, Busenberg, Iannelli. In atlas-lean zusätzlich nach Zaman, Gupur, Franceschetti, Thieme, Djaoue und Hethcote. In left-to-solve-biology und den kleineren Repos eine kürzere Liste (Altersstruktur, McKendrick, von Foerster, Okuwa, Inaba, Tudor und Ähnliches).

Keine Suche wurde von einem Sicherheitsfilter gestoppt.

## 5. Lücken

- Eine Codesuche über ganz GitHub steht dieser Sitzung nicht offen. Repos, die weder die Websuche noch die früheren Berichte kennen, fallen durch. Private Repos ohnehin.
- In atlas-lean zählt der Text nur in den genannten Ordnern, und bei Vorschlägen und Zweigen nur der letzte Stand. Ein Beweis unter ungewohntem Namen an anderer Stelle fällt durch.
- Von left-to-solve-biology sind nur zehn der vielen Forks im Text durchsucht.
- Von sntntHb gibt es rund 400 Repos. Gesehen habe ich die Namen der ersten 30 und der Treffer zu „epi“, dazu 30 von 80 zu „hlth“.
- Palomar habe ich nicht erneut durchsucht, siehe `CHECKLISTE.md` im Pull Request 324 (heute Vormittag, ohne Treffer).
- atlas-lean wächst täglich. Wird nicht heute eingereicht, lohnt vorher eine kurze Wiederholung.
