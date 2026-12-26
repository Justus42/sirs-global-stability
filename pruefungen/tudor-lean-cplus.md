# Prüfung der Zusatzaussage (c+) zu Tudors Vermutung: `threeGroups_miss`

26.12.2026, Prüfer: Claude Opus 5.6 (KI), dieselbe Sitzung wie bei `pr-317.md`, nicht Verfasser und nicht Leser der Aussage.
**Geprüfter Stand:** Commit `15f79118a7103912084fd50302662b6479087595`, aufgesetzt auf `e5c21b5` (Pull Request 317). Gebaut und geprüft ist `Miss.lean` am Stand `1455b32`, danach haben sich nur je eine Zeile in README und `AUSSAGE.md` geändert (nachgelesen). Er war bei der Prüfung noch in keinem Pull Request. Das Urteil hängt deshalb an den Prüfsummen:

| Datei | sha256 |
|---|---|
| `lean/SIRS/AgeGroups/Miss.lean` | `c8097e723d998eb1846e9c09c3a2cb54be7046d3fefccb91df7cc09c6d7a242e` |
| `verallgemeinerung/tudor-lean/AUSSAGE.md` | `5a38fdea664cd79c1a74d21b1a6f70245a713a50a18e36ede7852569b7a5ad45` |
| übrige Dateien in `lean/SIRS/AgeGroups/` | wie in `pr-317.md` |

Eigene Dateien: `code/tudor-lean-cplus/`.

## 1. Urteil

**Bestanden. `threeGroups_miss` beweist den Klartext. Es ist nichts zu ändern.**

**Klartext:** Im Beispiel mit drei Gruppen gibt es beliebig nahe an jedem Zustand Starts mit Infektion, deren Verlauf nicht ins innere Gleichgewicht läuft.

| Punkt | Urteil |
|---|---|
| Lean gleich Klartext | **hält**, Abschnitt 2 |
| Aussage gleich der vorab gelesenen Fassung (Pull Request 315, Stand `5afee79`) | **hält**, wörtlich |
| Bau von `Miss.lean` auf dem Stand `ef6b73e` im Container | **hält**, ohne Meldung |
| Bau in GitHub Actions (Protokoll, Abschnitt 4, Punkt 1) | **offen**, es gibt noch keinen Pull Request |
| Kein `sorry`, kein `native_decide`, nur die drei üblichen Axiome, Kopfzeile `module` | **hält**, `results/audit.txt` |
| `leanchecker` | **hält**, `results/leanchecker.txt` |
| Vorhandenes unverändert | **hält:** neu ist nur `Miss.lean`, dazu eine Importzeile, ein Satz in der README und der Text in `AUSSAGE.md`. Die sechs Dateien aus 317 sind gleich |
| Gegenproben | **hält**, Abschnitt 4 |

Bis der GitHub-Lauf grün ist, bleibt der Status „behauptet“. Prüfer und Verfasser sind dasselbe KI-Modell, kein Mathematiker hat das gelesen.

**README und `AUSSAGE.md`** geben (c+) richtig wieder. Befund 1 aus `pr-317.md` ist auch hier eingearbeitet.

## 2. Aussage

In `PlainMiss.lean.txt` steht die Aussage ohne einen Begriff des Repos, mit dem Modell aus `code/pr-317/Plain.lean.txt`, und ist aus `threeGroups_miss` hergeleitet (`plain_miss`):
Es gibt Raten für drei Gruppen, die alle Voraussetzungen der Vermutung erfüllen, alle positiv außer ε_i und ρ_3, mit genau einem inneren Gleichgewicht. Zu jedem Zustand aus B und jedem η > 0 gibt es einen Verlauf,
- der in B startet, mit Infizierten in mindestens einer Gruppe,
- dessen Start in jedem S_i und I_i um weniger als η von dem Zustand abweicht,
- und der **nicht** gegen das Gleichgewicht läuft.

**Folgerungen, ebenfalls in Lean:**
- `plain_no_attraction_three`: Tudors Vermutung ist für drei Gruppen auch dann falsch, wenn man „asymptotic stability region“ nur als „zieht alles an“ liest.
- `no_ball_attracted`: Um keinen Zustand gibt es eine noch so kleine Umgebung, deren Starts mit Infektion alle ins Gleichgewicht laufen.

**Was die Aussage nicht sagt:** dass die meisten Starts so sind, dass der Verlauf sich nie annähert, und wohin er läuft. „Nicht gegen das Gleichgewicht“ schließt zeitweise Nähe nicht aus. `AUSSAGE.md` nennt die beiden wichtigen Einschränkungen (die meisten, wohin).

## 3. Beweisweg

Widerspruchsbeweis, Schritt für Schritt nachgelesen:
1. Liefen alle Starts nahe an einem Zustand ins Gleichgewicht, dann auch alle aus einer offenen Menge im Inneren von B (`exists_inside`, `isOpen_inside`). Starts dort haben Infektion.
2. **Baire:** Abzählbar viele abgeschlossene Mengen („ab der Zeit k höchstens 10⁻¹⁵ entfernt“) überdecken eine Kugel, also enthält eine davon eine offene Menge. Abgeschlossen sind sie wegen der stetigen Abhängigkeit vom Start (`dist_le_of_solves`). Die Mengen sind außerhalb der Kugel aufgefüllt, damit sie den ganzen Raum überdecken. Der Punkt x wird danach in der Kugel gewählt, das Auffüllen schadet also nicht.
3. **Rückwärts:** Vom Zustand zur Zeit k, um r in einer festen Richtung verschoben, wird bis zur Zeit 0 zurückgerechnet (`exists_backwards`). Dafür ist das Modell außerhalb von [−1, 2] abgeschnitten. Der Verlauf bleibt höchstens 1 von einem Verlauf in B entfernt, dort ist nichts abgeschnitten. Der gefundene Start liegt in der Kugel aus Schritt 2, also in B. Nach dem Eindeutigkeitssatz ist es derselbe Verlauf wie der vorwärts gerechnete.
4. **Widerspruch:** Beide Verläufe bleiben ab k nahe am Gleichgewicht. `growing` ihrer Differenz ist zur Zeit k gleich 18937·r² > 0, wächst mindestens wie e^(t/5) und ist zugleich beschränkt (`growing_nonpos`).

Der Fall, vor dem die Vorablesung warnte (Rückwärtsverläufe können B verlassen), ist in Schritt 3 richtig behandelt.

## 4. Gegenproben

`gegenproben-miss.sh`, Ausgabe `results/gegenproben-miss.txt`. Unverändert läuft der Beweis durch. Ein eingebautes `sorry` in `growing_nonpos` erscheint bei `threeGroups_miss` als `sorryAx`. Alle sechs übrigen Änderungen scheitern: Verläufe laufen hinein, Abstand 0 erlaubt, Starts in der Nähe von Zuständen außerhalb von B, Starts ohne Infektion, Kugel 10⁻³ statt 10⁻¹⁵, beliebiger Zustand statt Gleichgewicht.
Das zeigt nur, dass der Beweis diese Bedingungen benutzt, nicht dass jede veränderte Aussage falsch ist. Sicher falsch ist „Abstand 0 erlaubt“: Wer im Gleichgewicht startet, bleibt dort.

## 5. Wiederholen

```sh
cd lean && lake exe cache get && lake build SIRS.AgeGroups.Miss   # `lean` 4.37.1 im Pfad
D=../pruefungen/code; T=$(mktemp -d)
cp $D/pr-317/Plain.lean.txt $T/Plain.lean; cp $D/tudor-lean-cplus/PlainMiss.lean.txt $T/PlainMiss.lean
export LEAN_PATH=$T:$(lake env printenv LEAN_PATH)
lean -R $T -o $T/Plain.olean -i $T/Plain.ilean $T/Plain.lean && lean $T/PlainMiss.lean
bash $D/tudor-lean-cplus/gegenproben-miss.sh .   # rund 1 Minute
```
