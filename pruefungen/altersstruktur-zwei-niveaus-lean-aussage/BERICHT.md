# Vorablesung: Lean-Aussage „zwei stabile Niveaus bei Altersstruktur“

25.12.2026, Leser: Claude Opus 5.6 (KI), andere Sitzung als der Verfasser, am Beweis nicht beteiligt.
**Gelesener Stand:** Zweig `claude/project-thread-b9tjva`, Kopf `88181ac`, `lean/SIRS/AgeStructure/LevelsStatement.lean` (sha256 `a8eef8b8afad5b93…`), Klartext `AUSSAGE.md` (sha256 `9d0be9d14f16ae05…`). Es gibt noch keinen Lean-Beweis. Status der Aussage bleibt **behauptet**.

## 1. Urteil

**Der Lean-Text kann unverändert bewiesen werden. Er sagt, was gemeint ist, ist nicht leer, und ich halte ihn für wahr. Im Klartext fehlen zwei Sätze (Befunde 1 und 2).**

| Frage | Ergebnis |
|---|---|
| Modell, Voraussetzungen, R0, Gleichgewicht, Verlauf wie bei Gegenbeispiel und Einpendeln | **ja**, der Commit fügt nur diese eine Datei hinzu und benutzt `Valid`, `Separable`, `HasR0`, `IsEndemicAE`, `IsSolutionAE` unverändert |
| „Läuft gegen“ wie in `ConvergenceTheorem` | **ja**, wörtlich gleich (`PrueferCheck.lean`, `Iff.rfl`) |
| Bereiche nicht leer | **ja**, das Gleichgewicht liegt selbst darin (`near_self`), siehe aber Befund 2 |
| Bereiche getrennt | **ja**, steht nicht wörtlich da, folgt aber (`regions`, in Lean gezeigt) |
| Bereiche echte Umgebungen | **ja** für die größte Abweichung über alle Alter, **nein** für den L¹-Abstand (Befund 1) |
| 1/1100 und 1/7 | **halten** in eigener Rechnung, Abschnitt 3 |
| Klartext gleich Lean-Text | **ja**, bis auf die beiden fehlenden Sätze |
| Nicht Enthaltenes genannt (genau drei, Existenz der Verläufe) | **ja** |

## 2. Befunde

**Befund 1, Klartext ergänzen: Der andere Abstand ist nicht benannt.** Der Klartext erklärt „weicht um höchstens ε ab“ richtig (in jedem Alter), sagt aber unter „Unterschiede zum Handbeweis“ nicht, dass Satz 2 dort im L¹-Abstand gilt. Keiner der beiden Begriffe folgt ohne Weiteres aus dem anderen. Weicht nur ein schmaler Altersstreifen stark ab, etwa alle Menschen einer einzigen Geburtswoche, so ist der L¹-Abstand winzig und Satz 2 greift, `Near` ist aber verletzt. Weder `IsStable` noch `AttractsNear` sagt dann unmittelbar etwas. Umgekehrt ist die Folgerung in Lean stärker, weil die Abweichung in jedem einzelnen Alter klein bleibt. Der Zustandsraum der Arbeit ist L¹, deshalb gehört das in den Klartext.
Vorschlag: „‚Stabil‘ ist hier mit der größten Abweichung über alle Alter gemeint, der Handbeweis nimmt den über die Alter gemittelten Abstand (L¹). Weicht nur ein schmaler Altersstreifen stark ab, ist das dort erfasst, hier in 1 und 2 nicht.“

**Befund 2, Klartext ergänzen: „nicht leer“ ist weniger, als es klingt.** Dass das Gleichgewicht im eigenen Bereich liegt, stimmt. Gäbe es aber außer den Gleichgewichten keine Verläufe, wären „stabil“ und „Einzugsbereich“ inhaltslos. Dass es zu jedem Anfang einen Verlauf gibt, steht in der Arbeit (Proposition 2.2), in Lean noch nicht.
Vorschlag: „Dass es in den Bereichen außer dem Gleichgewicht noch andere Verläufe gibt, folgt erst aus Proposition 2.2.“

**Hinweis 3, für den Beweis:** Oben ist wenig Platz, wenn man den genauen Wert des Gleichgewichts nicht benutzt. Meine Rechnung gibt dann als untere Schranke des Niveaus 3,024 bei erlaubten 3. Die Schranke braucht `|R − R'| ≤ ε` mit, denn aus S und I allein könnten je ε verloren gehen, zusammen fast 2ε, und 3 würde unterschritten. Mit eingegrenztem Gleichgewicht (3,825 bis 3,826) sind es 3,13.

**Hinweis 4, kein Mangel:** Die Zeit 0 kommt nicht vor, alles gilt ab einem t₀ > 0, wie in `ConvergenceStatement`. „Getrennt“ und „zwei verschiedene“ stehen nur mittelbar da, über die getrennten Niveaus. Der Zusatz `MiddleLevelTheorem` nennt sein Gleichgewicht nicht im selben Satz wie die beiden anderen, verschieden ist es wegen des Niveaus trotzdem.

## 3. Schwellen nachgerechnet

Eigene Programme, nur nach `LevelsStatement.lean` geschrieben. Die Programme des Verfassers habe ich nicht geöffnet.

**`bounds.py`** (Intervalle in Gleitkomma mit Sicherheitszuschlag, kein formaler Beweis). Ein Jahrgang beliebigen Alters weicht zur Zeit t₀ um höchstens ε ab, danach ist das Niveau *irgendeine* Funktion mit Werten im Fenster. Berechnet wird, wo das Niveau dann liegt. Liegt es streng im Inneren, kann es das Fenster nie verlassen.

| | Fenster | Niveau bleibt in, Gleichgewicht nur im Fenster bekannt | Gleichgewicht eingegrenzt | größtes ε, für das dieses Argument reicht |
|---|---|---|---|---|
| unten, ε = 1/1100 | 0,02 bis 0,05 | 0,0227 bis 0,0391 | 0,0237 bis 0,0356 | 0,00176 |
| oben, ε = 1/7 | 3 bis 5 | 3,024 bis 4,006 | 3,131 bis 4,005 | 0,168 |

Kontrolle: Mit ε = 0 bilden sich beide Fenster in sich ab. Vorzeichenwechsel von G(J) − J liegen bei 0,0288 bis 0,0289, 0,3218 bis 0,3220 und 3,825 bis 3,826. R0 = 14,537.

**`contraction.py`**: Im Fenster zieht sich das Niveau pro Lebensspanne mindestens auf das 0,37-fache (unten) und 0,38-fache (oben) zusammen. Der Handbeweis gibt 0,46 und 0,41 an, also vorsichtiger. Damit folgen beide Einzugsbereiche. Auch „stabil“ im Sinn von `IsStable` folgt: Eine Abweichung um ε in jedem Alter ändert das Niveau dauerhaft um höchstens ein festes Vielfaches von ε, und zwei Jahrgänge laufen höchstens um das 402-fache des Niveau-Unterschieds auseinander.

**`attack.py`** (Simulation, nur ein Hinweis): gezielte Suche nach dem schlimmsten Anfang, 17 Altersblöcke, je Block Verschiebung um ε zwischen zwei Gruppen, schrittweise verbessert, danach 700 Jahre gerechnet.

| | schlimmstes gefundenes Niveau bei der behaupteten Schwelle | Fenster wird erstmals verlassen |
|---|---|---|
| unten | 0,0326 (erlaubt 0,05) | zwischen ε = 0,005 und 0,008 |
| oben | 3,22 (erlaubt 3) | zwischen ε = 0,17 und 0,20 |

- **Innerhalb der Schwellen lief kein gefundener Anfang heraus.**
- Kontrolle, dass die Suche Ausreißer findet: bei größerem ε verlässt der Verlauf das Fenster, unten bei ε = 0,12 endet er auf dem oberen Niveau. Von oben nach unten hat die Suche keinen Wechsel gefunden, sie sucht dort aber nur das tiefste Niveau, nicht den Endzustand.
- 300 zufällige Anfänge, ein Drittel davon fast ohne Infizierte (Anteil bis 10⁻⁹): 97 enden unten, 203 oben. Alle lagen irgendwann eine Lebensspanne lang in einem Fenster, und keiner verließ es danach (`AttractsLevel`).

Die Schwellen sind also nicht die bestmöglichen. Das behauptet der Klartext auch nicht.

## 4. Übrige Punkte

- **Raten:** Tabelle im Kommentar, Definition und Handbeweis stimmen überein. Überleben 1 bis Alter 44, danach (70 − a)/26, Integral 57, also passt die Geburtenrate 1/57. Gewicht 1/40 in den Altern 22 bis 23 und 4 in den Altern 44 bis 70.
- **`Valid`** von Hand durchgesehen: beschränkt, messbar, Sterberate integrierbar unterhalb 70 und unendlich bis 70, Annahme 3.3.1 wegen 1/10⁸ überall erfüllt, 3.3.2 weil die Raten Treppenfunktionen sind. Alle Schranken dürfen von B abhängen.
- **Kein Widerspruch zum Einpendeln:** `SlowRecovery` gilt für `levelRates` nicht (`not_slow`, in Lean gezeigt).
- **Reihenfolge der Quantoren** in `IsStable`: ε hängt nur von η ab, nicht vom Verlauf und nicht von t₀. So ist es richtig.
- **Bau:** Die Datei baut im Container ohne `sorry`. `force_levelRates` und meine Sätze benutzen nur die drei üblichen Axiome (`PrueferCheck.txt`).

## 5. Grenzen

Leser und Verfasser sind dasselbe KI-Modell. Kein Mathematiker hat das gelesen. Neuheit und den Lean-Beweis habe ich nicht geprüft. Den Handbeweis habe ich zum Vergleich gelesen, nicht noch einmal geprüft. Die Raten sind künstlich.

**Nachrechnen:** in `code/` `python3 bounds.py`, `python3 contraction.py`, `python3 attack.py low 1/1100`, `python3 attack.py high 1/7`, `python3 attack.py random 1` (braucht numpy). In `lean/` auf dem gelesenen Stand: `lake env lean ../pruefungen/altersstruktur-zwei-niveaus-lean-aussage/code/PrueferCheck.lean`.
