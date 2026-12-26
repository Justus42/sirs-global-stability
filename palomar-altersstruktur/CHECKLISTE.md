# Checkliste für den Palomar-Eintrag zur Altersstruktur

Stand 26.12.2026, Claude Opus 5.6. **Entwurf, nichts eingereicht.** Einreichen tut nur Justus, und nur nach seiner Freigabe des Wortlauts.

## Angaben im Formular

| Feld | Wert |
|---|---|
| Projektpfad | `lean` |
| Vergleichsdatei | `lean/comparator-age-sirs.json` |
| Metadaten | `palomar-altersstruktur/formalization.yaml` |
| Commit | erst nach dem Merge |

## Sätze im Eintrag

| Satz in `lean/ChallengeAgeSIRS.lean` | Grundlage in `SIRS.AgeStructure` | Prüfbericht |
|---|---|---|
| `exactly_one_equilibrium` | `unique_equilibrium` | `pruefungen/pr-273.md` |
| `every_start_settles` | `settling` | `pruefungen/pr-290.md` |
| `factor_two_is_sharp` | `sharp` | `pruefungen/pr-316.md` |
| `unique_iff_factor_le_two` | `threshold` | `pruefungen/pr-316.md` |
| `two_stable_levels` | `two_levels` | `pruefungen/pr-289.md` |
| `level_between` | `middle_level` | `pruefungen/pr-289.md` |
| `starts_near_the_levels` | `level_starts` | `pruefungen/pr-300.md` |

**Bewusst weggelassen:** `counterexample` (mehrere Gleichgewichte bei R0 ≈ 10, der Sache nach in `sharp` und in `two_levels` mit `middle_level` enthalten), `convergence` (eng verwandt mit `settling`, dort vom Start aus formuliert) sowie `existence`, `start` und `almostEqual` (bekannt, Proposition 2.2 der Arbeit).

**Eigener Namensraum `AgeSIRS`:** Mit den Namen der Bibliothek hießen Hilfssätze in den beiden Dateien verschieden, und der Vergleich wäre gescheitert. Deshalb sind die Definitionen wiederholt und werden in `SolutionAgeSIRS.lean` übersetzt, wie beim Netzsatz.

## Erledigt

- [x] Aussagen- und Lösungsdatei bauen, nur die drei üblichen Axiome, `leanchecker` für die Lösungsdatei bestanden (im Container, 26.12.2026).
- [x] Eigener Abgleich beider Dateien im Container: alle in den sieben Aussagen benutzten Definitionen gleich.
- [x] Prüfskripte um das vierte Paar erweitert, mit eigenen Negativkontrollen. Vorhandene Prüfungen unverändert. Quelltextprüfung samt allen Kontrollen im Container bestanden.
- [x] Metadaten gegen das Schema v0.4 geprüft. Einzige Abweichung: Autor und Verantwortlicher als Objekt mit ORCID statt als Text, genau wie im registrierten Netzsatz.
- [x] Titel von Khan und Zaman 2018 und von Gupur und Li 2004 auf den Verlagsseiten oder bei Crossref nachgesehen. Gupur und Li (Reihenfolge laut Verlag, El-Doma zitiert umgekehrt): Seiten 643–652 laut Crossref, El-Doma druckt 645–654.
- [x] Englische Fassung des Bildes (`figure/figure_en.py`, nur die Beschriftung ist anders als beim Original).
- [x] Suche nach fremden Lean-Beweisen, siehe unten.
- [x] Gegenlese des Eintrags durch eine andere Sitzung am Stand fa6d1bf (`pruefungen/pr-324.md`): Lean und Prüfskripte bestanden, vier nötige Änderungen (N1 bis N4). N1 bis N3 und die Anregungen A1 bis A6 sind eingearbeitet, N4 steht unter „Offen“.

## Offen

- [ ] `lake comparator` und voller Lauf auf GitHub. Im Container fehlt `bwrap`. Der vierte Vergleich verlängert den Lauf, die Zeitgrenzen in `.github/workflows/lean.yml` sind unverändert.
- [ ] Bericht der Gegenlese (`pruefungen/pr-324.md`, Pull Request 325) vor diesem Eintrag mergen, die Texte verweisen darauf.
- [ ] Runde 14 in `LOG.md` nachtragen (Koordinator): Faktor 2 (314, 316), Bild und Erklärung (312, 322) und dieser Eintrag fehlen dort.
- [ ] Gegenlese durch ein Modell einer anderen Familie (Protokoll, Abschnitt 8). Bisher las Antigravity nur den Handbeweis zu zwei Niveaus und die Aussagen zu Eindeutigkeit und Einpendeln. Faktor 2, zwei Niveaus und gegebene Starts in Lean sowie die Texte hat keines gelesen.
- [ ] Welches Modell hinter Antigravity stand: Der Bericht nennt keines, `LOG.md` sagt „Gemini, Modellversion nicht ausgewiesen“. So steht es auch im Eintrag.
- [ ] Wortlaut von Titel und Abstract: Freigabe durch Justus. Danach keine Änderung ohne neue Freigabe.
- [ ] Bericht zur Suche im Quelltext (`literatur/2026-12-26_alter-lean-repos.md`, Pull Request 326) lesen lassen und vor diesem Eintrag mergen, die Texte verweisen darauf.
- [ ] Wird nicht am 26.12.2026 eingereicht: Suche in fremden Lean-Repos kurz vorher wiederholen, atlas-lean wächst täglich.
- [ ] Beide Prüfungen auf GitHub grün am Commit nach dem Merge.

## Suche nach fremden Beweisen, 26.12.2026, etwa 9:00 bis 9:15 Uhr (UTC)

| Wo | Wonach | Ergebnis |
|---|---|---|
| Websuche, vier Anfragen | Epidemiemodelle mit Alter in Lean und Mathlib; in atlas-lean und left-to-solve-biology; McKendrick–von Foerster; Isabelle, Coq, Rocq | kein Treffer zu einem Epidemiemodell mit Lebensalter (es gibt aber welche, siehe letzte Zeile). Gefunden: eine Arbeit zum einfachen SIR-Modell in Isabelle/HOL (arXiv 2605.02474) und eine zu Wachstumsrate und Reproduktionszahlen (arXiv 2605.30382), beide anderes Thema |
| Palomar, Schnittstelle, 4677 Einträge | 17 Suchwörter, dazu MSC 92D (nur die ersten 25 Treffer) | kein Eintrag zu Epidemien mit Altersstruktur. PALOMAR-2026-12-11-000035 betrifft die effektive Populationsgröße mit Altersstruktur, anderes Thema. Zu Epidemien sonst die beiden eigenen Einträge |
| Quelltext von atlas-lean, left-to-solve-biology mit zehn Forks und kleineren Repos (Literaturthread, 9:09 bis etwa 9:25 Uhr UTC, `literatur/2026-12-26_alter-lean-repos.md`) | Liste im Bericht | **kein fremder Beweis zu den sieben Sätzen.** Aber fremde Lean-Arbeit zu Epidemien mit Lebensalter in atlas-lean: ein Beweis zu Kumar und Abbas 2020 (lebenslange Immunität, Gleichgewichte als Lösungen einer Gleichung) und unbewiesene Zielaussagen zu Djaoué u. a. 2026. Beides ist in `EXPLAINER.md` und den Metadaten genannt, nicht nachgeprüft |

Keine Suche wurde vom Sicherheitsfilter gestoppt.

**Lücken:** Eine Codesuche über ganz GitHub gab es nicht. In atlas-lean sind nur die naheliegenden Ordner durchsucht, von left-to-solve-biology nur zehn Forks. Einzelheiten in Abschnitt 5 des Berichts. „Nicht gefunden“ heißt nicht „gibt es nicht“.

## Wortlaut, der leicht falsch wird

- **Grenze 2:** Entscheidend ist ω·δ, also wie oft die mittlere Dauer der Immunität in die Lebensspanne passt. „Bei fester Lebensspanne kann die Grenze höher liegen“ allein ist falsch (`pruefungen/altersstruktur-grenze-2-lean-aussage/BERICHT.md`, Abschnitt 4).
- **`sharp` sagt nichts über Stabilität.** Stabil sind nur die beiden Niveaus im Beispiel `levelRates`.
- **4 und 74 von 100** und der Umschlag bei knapp 3 von 100 sind gerechnet, nicht bewiesen.
- **Nicht als neu darstellen:** Existenz bei R0 > 1, kein Gleichgewicht mit Infektion bei R0 ≤ 1, genau eine Lösung je Start. Auch sonst kein Anspruch auf Neuheit.
