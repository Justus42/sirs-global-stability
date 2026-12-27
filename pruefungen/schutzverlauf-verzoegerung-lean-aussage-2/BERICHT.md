# Prüfbericht: Lean-Aussage „feste Verzögerung und Sättigung“, Fassung 2 (jede Anfangsgröße, global asymptotisch stabil)

27.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Beweis nicht beteiligt. Dieselbe Sitzung hat Fassung 1 gelesen (`../schutzverlauf-verzoegerung-lean-aussage/BERICHT.md`), dort steht der Abgleich von Gleichungen, Raten, R0, (6.2) und (6.3) mit dem Original.
Geprüft: `AnySize.lean` (sha256 `9c75e179de97d49759a7884c0f822a119fa486180d843bf997b465514efc0f77`) und `AUSSAGE.md` (`e6c0290b6148464b01bb2a4562a12769ead620d8404931772c26eed5eb4116ab`), beide nicht im Repo. `Statement.lean` ist gegenüber Fassung 1 unverändert (`e4180286…`).
Reihenfolge: zuerst nur `AnySize.lean`, dann `AUSSAGE.md` und das Original (Enatsu, Nakata, Muroya 2012, Textauszug und Seiten 2, 9, 10 als Bild).
**Den Lean-Beweis habe ich nicht geprüft**, das macht eine andere Sitzung. Bis dahin bleibt alles „behauptet“.

## Urteil

**Die Aussage ist richtig gefasst, an `AnySize.lean` ist nichts zu ändern.** Sie enthält alle Starts des Originals, der Abstand ist der des Originals, und „global asymptotisch stabil“ hat die übliche Bedeutung. **Ist der Beweis geprüft, beantwortet sie die offene Frage vom Ende von Abschnitt 6 für das System (6.1), so wie sie dort steht.** Mehr nicht (Abschnitt 5).

Zu `AUSSAGE.md` nur Vorschläge (Abschnitt 4, Frage 3). Der Satz „Diese Aussage hat noch niemand anderes gelesen“ ist mit diesem Bericht überholt.

Kennzeichnung: **(L)** in Lean bewiesen, `code/PrueferCheck.lean.txt`, nur die drei üblichen Axiome. **(H)** von Hand. **(R)** gerechnet, `code/near.cpp`, Gleitkomma, nur ein Hinweis.

## 1. Was die Lean-Datei sagt, in eigenen Worten

Dasselbe Modell wie in Fassung 1, aber die Bevölkerung darf am Start beliebig groß sein. S(0) und R(0) sind nicht negativ, I ist auf [−h, 0] stetig und nicht negativ.

- Ist δ > 0, gibt es zu jedem solchen Start genau einen Verlauf. Nichts wird negativ, und die Größe der Bevölkerung läuft gegen B/μ.
- Ist δ > 0 und R0 > 1, gilt für das Gleichgewicht mit Infektion zweierlei. **Nahebleiben:** Zu jedem Abstand η gibt es ein ζ, sodass jeder Verlauf für alle t ≥ 0 näher als η bleibt, wenn S(0), R(0) und I auf ganz [−h, 0] näher als ζ am Gleichgewicht liegen. **Hinlaufen:** Jeder Verlauf, bei dem irgendwann in [−h, 0] jemand infiziert war, läuft dorthin.
- Dasselbe noch einmal, wenn (6.2) und (6.3) beide verletzt sind.

Das deckt sich mit `AUSSAGE.md`.

## 2. Vergleich mit dem Original

| | Original | Lean | Urteil |
|---|---|---|---|
| Starts | (1.2): S und R auf [−h, 0] konstant, I stetig und ≥ 0, alle drei zur Zeit 0 positiv, Größe beliebig | `Start.Admissible` mit `Infected` | **alle Starts des Originals sind enthalten** (L, `PaperStart.ok`), dazu einige mehr. Es gibt Starts des Originals zu jeder Größe (L, `every_size`) |
| Abstand | Supremumsnorm auf C([−h, 0]) | S und R zur Zeit 0, I auf ganz [−h, 0] | gleich, weil S und R auf [−h, 0] konstant sind |
| „global asymptotisch stabil“ | nirgends eigens definiert | nahe bleiben und hinlaufen | **übliche Bedeutung.** Ich habe die Lehrbuchfassung selbst hingeschrieben, mit dem ganzen Stück des Verlaufs auf [t−h, t] als Zustand. Sie folgt aus der Lean-Definition (L, `usual_of`) |
| Nahebleiben gilt für | alle Starts in der Nähe | alle zulässigen Starts in der Nähe, auch mit etwas anderer Größe | gleich. Das ist mehr als Nahebleiben nur bei der Größe B/μ |
| „global“ | alle Starts mit I(0) > 0 | alle Starts mit Infektion in [−h, 0] | gleich oder mehr |
| offene Frage | Stabilität von E\* in (6.1), wenn (6.2) und (6.3) verletzt sind | `BothFailAnySize`, dazu `BothFailExample` | gleich. In den Worten des Originals folgt die Antwort aus `StableAnySize` (L, `question`) |

**Eine Kleinigkeit:** Das Original sagt, dass S, I und R positiv bleiben. Lean sagt nur „nicht negativ“. Für die Stabilität ist das gleichgültig.

## 3. Erfüllbar, banal wahr, Randfälle

- **Nicht leer:** Zulässige Raten mit R0 > 1, auch im offenen Fall, gibt es (`BothFailExample`, in Lean bewiesen im Bericht zu Fassung 1). Starts gibt es zu jeder Größe, und zu jedem Start einen Verlauf (`ExactlyOneCourseAnySize`). „Für jeden Verlauf“ spricht also nicht über nichts.
- **Fassung 2 enthält Fassung 1:** `Settling` und `BothFail` folgen sofort (L, `settling_of`, `bothFail_of`).
- **`BothFailAnySize` ist keine eigene Aussage**, sondern folgt aus `StableAnySize` (L, `bothFailAnySize_of`). Das steht so in `AUSSAGE.md`.
- **Infektion am Start ist beim Hinlaufen nötig** (L, `infected_needed`): Ohne sie bleibt I = 0. **R0 > 1 ist nötig** (L, `R0_needed`): sonst gibt es kein Gleichgewicht mit Infektion.
- **Kein Trick beim Nahebleiben:** ζ wird vor dem Start gewählt und gilt für alle Starts und alle Zeiten. Es darf von den Raten und von h abhängen, das ist üblich.
- **h = 0 und α = 0** sind ausgeschlossen, wie im Original. **δ = 0** fehlt, dort gilt (6.3), also Folgerung 6.1 des Originals.
- **Ist die Aussage plausibel?** Ja (H): Die Größe der Bevölkerung läuft unabhängig von allem anderen wie e^(−μt) gegen B/μ. Sie stört das System aus Fassung 1 also nur vorübergehend.
- **Rechnung (R):** 400 zufällige Fälle, in denen beide Bedingungen verletzt sind, mit nahen Starts anderer Größe und schwankendem I auf [−h, 0]. Der Abstand wächst höchstens auf das 6-Fache des Anfangsabstands, bei Anfangsabständen von 10⁻², 10⁻⁴ und 10⁻⁶ ähnlich, und geht dann gegen 0. So muss es bei Stabilität sein. Zum Hinlaufen von weit her siehe Fassung 1, dort starteten 400 Fälle mit anderer Größe.

## 4. Die drei Fragen aus `AUSSAGE.md`

1. **Übliche Bedeutung, und muss `stays_near` die Infektion verlangen?** Ja, übliche Bedeutung. Nein, muss es nicht: Wer näher als I₁ am Gleichgewicht startet, hat Infektion am Start (L, `infected_of_near`), und ein kleineres ζ ist immer auch erlaubt.
2. **Enthält `Start.Admissible` alle Starts des Originals?** Ja, zusammen mit `Infected` (L, `PaperStart.ok`).
3. **Liste und Vorschlag für den Eintrag?** Die Liste stimmt, der Vorschlag ist vorsichtig genug. Drei Ergänzungen würde ich machen:
   - „für jeden Start mit Infektion“ und „R0 > 1, δ > 0“ dazuschreiben, damit der Satz auch allein stimmt.
   - Nicht nur die verteilte Verzögerung ausnehmen, sondern auch andere Funktionen G.
   - Laut `literatur/2026-12-27_schwankung-saettigung-neuheit.md`, Abschnitt 5, stellen zwei weitere Arbeiten verwandte offene Fragen (Enatsu u. a. 2012 in J. Appl. Math. Comput., Enatsu und Nakata 2014). Diese sind allgemeiner. Der Eintrag soll nicht so klingen, als seien auch sie beantwortet.

## 5. Was man danach sagen darf

**Erst wenn eine andere Sitzung den Beweis geprüft hat und der GitHub-Lauf grün ist.**

> **Deutsch:** Enatsu, Nakata und Muroya (2012) lassen für ihr System (6.1), ein SIRS-Modell mit fester Verzögerung und der Ansteckung βS(t)·I(t−h)/(1+αI(t−h)), offen, ob das Gleichgewicht mit Infektion global asymptotisch stabil ist, wenn ihre Bedingungen (6.2) und (6.3) beide verletzt sind. Für dieses System zeigen wir in Lean, dass es das ist: für alle R0 > 1, jede Rate δ > 0, jede Verzögerung und jeden Start mit Infektion. Für verteilte Verzögerungen und andere Ansteckungsgesetze sagt das nichts.

> **English:** For their system (6.1), an SIRS model with a fixed delay and incidence βS(t)I(t−h)/(1+αI(t−h)), Enatsu, Nakata and Muroya (2012) leave open whether the endemic equilibrium is globally asymptotically stable when their conditions (6.2) and (6.3) both fail. For this system we prove in Lean that it is, for all R0 > 1, every rate δ > 0 of immunity loss, every delay and every initial condition with infection. This says nothing about distributed delays or other incidence functions.

**Man darf sagen:** Die Frage vom Ende von Abschnitt 6 ist für System (6.1) beantwortet, mit Ja.

**Man darf nicht sagen:**

- dass damit auch System (1.1) mit verteilter Verzögerung, andere Funktionen G oder die Fragen in den beiden anderen Arbeiten beantwortet sind,
- dass das die erste oder einzige Antwort ist. Die Suche hat keine andere gefunden, sie hat aber benannte Lücken (Literaturbericht, Abschnitt 5),
- dass das Zahlenbeispiel des Originals (α = 1,1, δ = 0,003) ein offener Fall war,
- dass das Original einen Fehler im Satz hat. Unstimmig ist nur sein Zahlenbeispiel,
- etwas über das Tempo oder R0 ≤ 1.

## 6. Grenzen dieser Prüfung

- `ExactlyOneCourseAnySize` und `StableAnySize` habe ich nicht bewiesen und ihren Lean-Beweis nicht geprüft. `BEWEIS.md` habe ich nur zum Verständnis gelesen, das Urteil stützt sich nicht darauf.
- Die beiden weiteren Arbeiten kenne ich nur aus dem Literaturbericht.
- Neuheit habe ich nicht untersucht. Prüfer und Verfasser sind dasselbe KI-Modell, kein Mathematiker hat das gelesen.

## 7. Nachrechnen

`Statement.lean` und `AnySize.lean` nach `lean/SIRS/InfectionDelay/`, in `lean/`: `lake build SIRS.InfectionDelay.AnySize`, dann `python3 -I scripts/source_check.py .` (bei mir ohne Meldung). Dann `code/PrueferCheck.lean.txt` als `.lean` mit `lake env lean`, Axiome in `PrueferCheck.txt`. Rechnung: `g++ -std=c++17 -O3 -fopenmp near.cpp -o near && ./near`, wenige Sekunden, Ausgabe in `near.txt`.
