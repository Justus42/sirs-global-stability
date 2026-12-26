# SIRS mit Altersstruktur, zu jedem Anfang genau ein Verlauf, wie es in Lean steht

Stand 25.12.2026, Claude Opus 5.6 (KI). **Status: geprüft** (`pruefungen/pr-290.md`, `level_starts` in `pruefungen/pr-300.md`, beide Prüfungen auf GitHub grün). Die Aussage hat eine andere Sitzung vorab gelesen und nichts beanstandet (`pruefungen/altersstruktur-existenz-lean-aussage/BERICHT.md`), `ExistenceStatement.lean` ist seitdem unverändert. Lean nimmt den Beweis an, ohne Lücke und nur mit den drei üblichen Axiomen. Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Neu ist die Aussage nicht: 1 steht als Proposition 2.2 bei Okuwa, Inaba, Kuniya 2019.

Baut auf `../altersstruktur-einpendeln-lean/BEWEIS.md` auf und schließt die dort genannte Lücke.

## 1. Was bewiesen ist

Aussagen: `lean/SIRS/AgeStructure/ExistenceStatement.lean`. Beweise: `ExistenceMain.lean` im selben Ordner. Modell, Voraussetzungen (`Valid`) und Verlauf (`IsSolutionAE`) sind unverändert die von `convergence`.

> **1. `existence`** (`ExistenceTheorem`, Proposition 2.2 der Arbeit)**.** Es gelten die Voraussetzungen der Arbeit. Dann gibt es zu jedem zulässigen Anfang einen Verlauf für alle Zeiten t > 0, der dort beginnt. Jeder andere Verlauf mit demselben Anfang stimmt zu jeder Zeit t > 0 und in jedem Alter von 0 bis ω mit ihm überein.
>
> **2. `start`** (`StartTheorem`)**.** Umgekehrt beginnt jeder Verlauf in genau einem zulässigen Anfang.
>
> **3. `almostEqual`** (`AlmostEqualTheorem`)**.** Stimmen zwei Anfänge in fast jedem Alter überein, dann stimmen die Verläufe zu jeder Zeit t > 0 in fast jedem Alter überein, und bei allen nach der Zeit 0 Geborenen (Alter a < t) in jedem Alter.
>
> **4. `settling`** (`SettlingTheorem`)**.** Zusätzlich seien die Kontakte trennbar, γ(a) ≤ 2δ(a) in fast jedem Alter und R0 > 1. Dann gibt es ein Gleichgewicht mit Infektion, sodass gilt: Zu jedem zulässigen Anfang, bei dem jemand infiziert ist (∫ I₀(a) da > 0), gibt es genau einen Verlauf, und S, I, R laufen für t → ∞ gegen dieses Gleichgewicht, gleichmäßig in allen Altern von 0 bis ω.

Infizierte nur auf einer Nullmenge von Altern zählen in 4 nicht. Für 1 bis 3 müssen die Kontakte **nicht** trennbar sein, und über R0 und γ, δ wird nichts weiter verlangt.

**Zulässiger Anfang** (`IsStart`): S₀, I₀, R₀ sind im Alter messbar, nicht negativ, und zusammen ergeben sie die Bevölkerung N(a). Stetig müssen sie nicht sein. Das ist der Zustandsraum C aus (2.9), dort in Anteilen: i, r ≥ 0 und i + r ≤ 1. Im Alter 0 ist jeder Wert erlaubt, auch wenn Neugeborene sonst gesund sind. Über das Alter ω wird nichts verlangt, es erreicht niemand.

**Beginnt in** (`StartsAt`): Wer zur Zeit 0 das Alter a hat, hat zur Zeit t das Alter a + t. Für t → 0 laufen S, I, R entlang jedes dieser Jahrgänge gegen den Wert des Anfangs im Alter a.

> **`level_starts`** (Zusatz, Aussage in `LevelStartsStatement.lean`, Beweis in `LevelStartsMain.lean`). Bei den künstlichen Raten `levelRates B` aus `../altersstruktur-zwei-niveaus-lean/BEWEIS.md` gibt es zwei Gleichgewichte mit Infektion, ein unteres mit einem Niveau zwischen 1/50 und 1/20 und ein oberes mit einem Niveau zwischen 3 und 5 (Niveau: die Infizierten aller Alter, gewichtet mit ihrer Ansteckungskraft). Sei ε > 0 und kleiner als 1/1100 (unten) oder 1/7 (oben). Dann gilt:
> 1. Zu jedem zulässigen Anfang, der in jedem Alter unter 70 bei S, I und R um höchstens den Anteil ε der Menschen dieses Alters vom Gleichgewicht abweicht, gibt es genau einen Verlauf, und er läuft gegen dieses Gleichgewicht, gleichmäßig in allen Altern.
> 2. Es gibt einen solchen Anfang, bei dem die Gesamtzahl der Infizierten eine andere ist als im Gleichgewicht.

Damit handelt `two_levels` nicht nur von den Gleichgewichten selbst. Weg: Die Anteile ändern sich entlang jedes Jahrgangs höchstens mit fester Geschwindigkeit (`Mild.lip_abs`). Wer zur Zeit 0 nahe am Gleichgewicht ist, ist es deshalb kurz danach noch, mit etwas größerem Abstand (`near_of_start`), und dann greift `two_levels`. Für Punkt 2 wird ein kleiner Anteil aller Menschen zu den Empfänglichen verschoben.

**Unterschiede zur Arbeit:**

- Die Arbeit rechnet mit Klassen von Funktionen, die in fast jedem Alter gleich sind, und mit „mild solutions“, also der Integralgleichung (2.17). Hier hat jeder Verlauf in jedem Alter einen Wert, und die Gleichungen gelten entlang jedes Jahrgangs in fast jedem Alter. Dass es auf Nullmengen nicht ankommt, sagt Aussage 3. Die Gleichheit mit (2.17) selbst ist nicht formalisiert.
- Schranken an die Raten gelten hier in jedem Alter, in der Arbeit in fast jedem (steckt in `Valid`).
- `Valid` enthält auch Annahme 3.3 der Arbeit (die Ältesten können jeden anstecken, β ist im Mittel stetig). Proposition 2.2 setzt sie nicht voraus, Aussage 1 ist hier also etwas enger formuliert. Die Beweise von 1 bis 3 benutzen sie nicht. In Lean als eigener Satz ohne sie steht das nicht.

**Nicht enthalten:** Verläufe, die nur bis zu einer endlichen Zeit gegeben sind, wie stark der Verlauf vom Anfang abhängt, Verläufe rückwärts in der Zeit, Mücken, mehrere Gruppen, zeitabhängige Raten.

**Kontrolle, dass die Voraussetzung erfüllbar ist:** In jedem Alter ist derselbe Anteil θ zwischen 0 und 1 infiziert, der Rest empfänglich. Das ist für alle zulässigen Raten ein zulässiger Anfang (`isStart_const`).

## 2. Weg des Beweises

Gerechnet wird mit den Anteilen s, i, r an der Bevölkerung, entlang jedes Jahrgangs.

| Datei in `lean/SIRS/AgeStructure/` | Inhalt |
|---|---|
| `ExistenceStatement` | die Aussagen |
| `Mild` | die Integralgleichung: genau eine Lösung zu jedem Anfang |
| `MildProperties` | Anteile bleiben Anteile, Stetigkeit im Alter ab t = ω |
| `ModelMild` | Verläufe des Modells und Lösungen der Integralgleichung entsprechen einander |
| `ExistenceMain` | die vier Sätze und das Beispiel |

1. **Abschneiden.** In der rechten Seite werden s, i, r bei 0 und 1 abgeschnitten. Dann ist sie beschränkt und Lipschitz-stetig.
2. **Existenz** (`exists_mild`): schrittweise Näherung. Jeder Schritt halbiert den Abstand, gemessen mit dem Gewicht e^(−Kt), daher gilt es für alle Zeiten zugleich.
3. **Anfang nur bis auf eine Nullmenge messbar** (`exists_mild'`): Für jeden Jahrgang wird ein messbarer Anfang benutzt, der dort den richtigen Wert hat. Nach 4 ändert das die Ansteckungskraft nicht.
4. **Eindeutigkeit** (`Mild.unique`): dieselbe Abschätzung für zwei Lösungen. Sie erlaubt Unterschiede der Anfänge auf einer Nullmenge.
5. **Abschneiden ändert nichts** (`Mild.mem`): Wird ein Anteil 0, kann er nicht weiter fallen, und die Summe bleibt 1.
6. **Stetigkeit im Alter ab t = ω** (`Mild.continuousWithinAt`): Die Ansteckungskraft in festem Alter ist stetig in der Zeit, weil Verschieben im Mittel stetig ist. Zwei fast gleichzeitig geborene Jahrgänge haben daher fast dieselben Anteile (Gronwall).
7. **Rückweg** (`exists_mild_of_solution`): Jeder Verlauf ändert seine Anteile höchstens mit fester Geschwindigkeit. Also gibt es für t → 0 einen Grenzwert, den Anfang.
8. **Aussage 4** folgt aus 1 und `convergence`. Dazu gehört: Ist am Anfang jemand infiziert, dann auch zu einer Zeit t > 0 (`infected_of_start`). Den Hinweis, dass dafür der Grenzwert auf einer Folge t → 0 genügt, gab der Leser der Aussage. Der Beweis ist selbst geschrieben, seine Lean-Zeilen sind nicht übernommen.

## 3. Prüfen

```sh
cd lean && lake exe cache get && scripts/check.sh
```

Lokal gelaufen am 25.12.2026: Bau von `SIRS.AgeStructure.ExistenceMain`, `source_check.py`, Axiomprüfung für den Ordner und `leanchecker` für die fünf neuen Dateien und `ConvergenceStatement`. Den vollen Lauf macht GitHub.
