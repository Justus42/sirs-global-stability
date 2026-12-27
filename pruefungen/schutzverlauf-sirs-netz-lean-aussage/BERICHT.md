# Prüfbericht: Lean-Aussage „SIRS mit beliebigem Ansteckungsverlauf im Netz von Städten“

27.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Handbeweis nicht beteiligt. Dieselbe Sitzung hat die Aussage für eine Bevölkerung geprüft (`../schutzverlauf-sirs-lean-aussage/`).
Geprüft: `Statement.lean` (sha256 beginnt mit `fbc3cea7`, vorgesehen für `lean/SIRS/InfectionNetwork/`) und `AUSSAGE.md` (`3eed8648`), beide noch nicht im Repo, übersetzt auf Stand **`9d7c0cc`** (PR 371). Reihenfolge: zuerst nur die Lean-Datei, dann `AUSSAGE.md`, `verallgemeinerung/schutzverlauf-sirs/SATZ.md`, `verallgemeinerung/schutzverlauf-sirs-lean/BEWEIS.md` und `verallgemeinerung/schutzverlauf-klasse/SATZ.md`, Abschnitte 1 bis 6.
Der Hauptsatz `Settling` und `ExactlyOneCourse` haben noch keinen Lean-Beweis und bleiben „behauptet“.

## Urteil

**So beweisen. An den Definitionen und Aussagen in Lean ist nichts zu ändern.** Modell, Richtung der Indizes, R0, Irreduzibilität und Gleichgewicht sind richtig gefasst. Die Beweisskizze trägt, auch bei Städten mit und ohne Geburten im selben Netz. Ein Gegenbeispiel habe ich nicht gefunden.

**Zwei Erklärungstexte sollten berichtigt werden** (kein Einfluss auf den Beweis):

1. **`nextGen` ist bei verschieden großen Städten nicht die Zahl der Angesteckten.** So steht es aber im Kommentar zu `nextGen` und in `AUSSAGE.md`. Weil mit Anteilen gerechnet wird, ist der Eintrag (i, j) diese Zahl mal Einwohner von j geteilt durch Einwohner von i. R0 ist trotzdem richtig, denn beide Matrizen sind ähnlich und haben dieselben Eigenwerte. Vorschlag: „In cities of equal size this is the number of people …; otherwise that number times the size of `j` divided by the size of `i`, which does not change `R0`.“
2. **„Infection in at least one city“ heißt genau: Infektion wirkt auf mindestens eine Stadt ein.** `(A i).Infected` sagt, dass in Stadt i eine Ansteckungskraft ankommt. Woher sie kommt, bleibt offen, auch aus anderen Städten oder von außen. Vorschlag für den Kommentar zu `Settling`: „whose start contains infection that reaches at least one city“. Der übernommene Kommentar „If it is, nobody is ever infected“ gilt im Netz erst, wenn `F₀` in **allen** Städten fast überall null ist.

Kennzeichnung: **(L)** in Lean bewiesen, `code/PrueferCheck.lean.txt`, nur die drei üblichen Axiome. **(H)** selbst von Hand nachgerechnet. **(R)** selbst gerechnet, `code/sim.cpp`, ohne Fehlerschranken, nur ein Hinweis. **(G)** nur gelesen.

## 1. Was die Lean-Datei sagt, in eigenen Worten

Endlich viele Städte, jede mit eigenen Raten c, d für zwei aufeinanderfolgende exponentielle Schutzabschnitte und eigener Sterberate m ≥ 0. Gerechnet wird mit Anteilen je Stadt. Tote werden sofort durch empfängliche Neugeborene derselben Stadt ersetzt. `lam i j a` sagt, wie stark ein vor der Zeit a Angesteckter aus Stadt j im Mittel auf Stadt i wirkt. Für jedes Paar ist der Verlauf frei, solange er messbar, nicht negativ und durch ein Vielfaches der Wahrscheinlichkeit beschränkt ist, in Stadt j noch geschützt zu sein.

Zu jedem Start gibt es genau einen Verlauf, ohne negative Werte und ohne Bedingung an das Netz. Kommt man von jeder Stadt über positive Einträge in jede andere und ist der Spektralradius größer als 1, gibt es genau ein Gleichgewicht mit Infektion, und dort ist sie in jeder Stadt. Jeder Verlauf, bei dem anfangs auf mindestens eine Stadt eine Ansteckungskraft wirkt, läuft in allen Städten dorthin. Drei weitere Aussagen sind Kontrollen der Definitionen.

## 2. Modell, Raten, Indizes, R0, Gleichgewicht (Frage 1)

| Fundstelle | Befund | Art |
|---|---|---|
| `Net.link i j` | richtig: Raten und Sterblichkeit von Stadt j, der Quelle, Wirkung auf Stadt i. Im Kern steht also e^(−m_j·a), und beschränkt wird mit dem Schutz in j | H |
| `IsCourse.y_eq`, `z_eq` | richtig, jede Stadt mit ihren eigenen Raten und ihrem eigenen `F i` | H |
| `IsCourse.F_eq` | richtig: Summe über die Quellstädte j, dort `(1 − y j − z j) * F j` Neuansteckungen | H |
| `Valid` | richtig. Verlangt für jedes Paar dasselbe, bei mindestens einer Stadt also auch alle Raten c, d > 0 | H |
| `nextGen`, `R0` | richtig, Index wie in `F_eq`. Text siehe Urteil, Punkt 1 | H |
| `R0` | passt zum schon bewiesenen klassischen Netzsatz: gleich dessen R0 mit den Raten aus Schritt 4 der Skizze | L (`classical_R0`) |
| `IsIrreducible` | richtig. Mathlib verlangt Wege positiver Länge, eine einzelne Stadt muss sich also selbst anstecken können. Das erzwingt R0 > 1 ohnehin | H, L (`onePopulation`) |
| `IsEndemic` | richtig. Von den Vorzeichenbedingungen ist nur `0 ≤ y` eine Einschränkung, die beiden anderen folgen | L (`bounds_follow`) |

`0 ≤ y` ist nötig: Bei zwei gleichen, schwach gekoppelten Städten (`nextGen` = 3 auf der Diagonale, 1/10 daneben) haben die Gleichungen auch eine Lösung mit einem negativen y (H).

## 3. Verläufe, Einpendeln, Randfälle (Fragen 2 und 3)

- **Genau ein Verlauf:** Die Begründung für eine Bevölkerung überträgt sich, denn die Schranke für F gilt je Quellstadt und summiert sich (H). Der Fall ohne Städte ist harmlos: Es gibt den leeren Verlauf, und R0 = 0.
- **`EndemicLevel` stimmt schon jetzt.** Ich habe es in Lean vollständig aus dem vorhandenen Netzsatz `globallyStable` hergeleitet, wie Schritt 4 der Skizze es vorsieht (L, `endemicLevel`). Es fehlte dort nur der Hinweis, dass R0 beim Umrechnen gleich bleibt.
- **Die Voraussetzungen sind vereinbar** (L, `exampleTheorem`). Auch alle heiklen Fälle zugleich gehen: zwei Städte, Geburten nur in der zweiten, keine steckt sich selbst an, beliebige Latenz, nirgends anfangs Empfängliche, `F₀` nur in der ersten Stadt nicht null, irreduzibel, R0 > 1 (L, `hard_case`).
- **Eine einzige Stadt ist genau die Fassung für eine Bevölkerung** (L, `onePopulation`). Außerdem folgt der Hauptsatz für eine Bevölkerung aus dem für das Netz (L, `settling_one`). Es ging also nichts verloren.
- **`ConstantCourse`** stimmt, auch ohne Irreduzibilität (H): `F ≠ 0` liefert ein Paar mit positivem Eintrag und Neuansteckungen in j, also ist `F₀` dort nahe 0 positiv. `F₀` ist integrierbar, weil die Kerne exponentiell abklingen.
- **Stadt anfangs ohne Empfängliche:** Weil c, d > 0 sind, gibt es dort nach jeder positiven Zeit wieder welche, auch bei m = 0 (H).
- **Stadt ohne eigene Ansteckung:** unproblematisch, der Weg führt über Rundwege im Netz (H, Abschnitt 4).
- **Zu stark?** `F₀` ist in jeder Stadt frei und muss nicht zu y₀, z₀ passen. Das lässt mehr Starts zu, als das Modell hat, und macht den Satz stärker, nicht falsch. Das steht in `AUSSAGE.md`.

`AUSSAGE.md` sagt sonst dasselbe wie die Lean-Datei. Die drei genannten Unterschiede zum Handbeweis stimmen: Mischung der Städte mit und ohne Geburten, nur messbares `lam`, Start ganz ohne Empfängliche.

## 4. Die Beweisskizze (Frage 4)

Bezeichnungen wie in `AUSSAGE.md`, dazu φ_j = J_j/J_j*, H(x) = x − ln x, g_ij der auf Integral 1 gebrachte Kern, G_ij(u) sein Rest ab u.

1. **Schritt 1 stimmt (H).** Im Gleichgewicht ist J_i* = (1−ρ_i)/T_i mit den Raten der Stadt i, also ist Lemma B anwendbar. In Lean gelten `energy_deriv`, `loss_nonneg` und `eq_of_loss_eq_zero` schon für ein beliebiges ρ zwischen 0 und 1, nicht nur für 1/R0 (G). Sie sind je Stadt direkt brauchbar.
2. **Schritt 2 stimmt (H).** N_i ≥ Σ_j a_ij·(g_ij∗φ_j) und Σ_j a_ij = J_i*. Der Fehler ist Σ_j a_ij(1−μ_ij)(1−ln(N_i/J_i*)) und klingt ab, sobald |ln N_i| höchstens linear wächst.
3. **Die Gewichte stimmen (H).** Es ist
   ```
   U_i' ≤ −J_i*·H(φ_i) + Σ_j a_ij·(g_ij∗H(φ_j)) − D_i + (abklingend).
   ```
   Nach Multiplikation mit v_i und Summe über i bekommt H(φ_j) hinten das Gewicht Σ_i v_i a_ij. Vorn steht v_j J_j* = Σ_i v_j a_ji. Beides ist nach Wahl der v gleich. Der Speicher ist W = Σ_ij v_i a_ij ∫G_ij(t−q)H(φ_j(q))dq und nicht negativ, weil H ≥ 1 ist. `exists_balancing_weights` hat genau diese Form, anzuwenden mit W = `nextGen` und A = (a_ij).
4. **Schritt 4 stimmt (L).**
5. **Schritt 5 geht (H).** Aus J_j > 0 auf einer Zeitmenge mit positivem Maß folgt längs jeder Kante ein Intervall mit F > 0. Einmal um einen Rundweg durch j verschiebt sich dieses Intervall um eine feste Strecke und wird um eine feste Strecke länger, dabei schrumpft die Schranke um einen festen Faktor. Irgendwann überlappen sich die Intervalle. Das gibt eine Halbachse mit einer höchstens linear wachsenden Schranke für −ln F_j, und längs der Wege für jede andere Stadt. Zwei Punkte für Lean: Bei einem Rundweg der Länge 1 muss man ihn zweimal gehen, weil erst die Faltung zweier Kerne stetig ist. Und t₁ muss so spät liegen, dass F_i und z_i in **allen** Städten positiv sind, denn anfangs unberührte Städte haben dort 0.

**Mischung mit m_i = 0 und m_i > 0:** D_i zerfällt in einen Teil mit m_i und einen mit d_i. Der zweite verschwindet nur im Gleichgewicht, und d_i > 0 gilt immer. m_i = 0 schadet also nirgends (H).

**Suche nach einem Gegenbeispiel (R).** Netze mit 2 bis 4 Städten, zufällige Raten, je Kante ein eigener Ansteckungspuls mit Verzögerung bis 6 und Breite 0,05 bis 3, R0 von 1,1 bis 10, Infektion wirkt anfangs nur auf eine Stadt.

| Lauf | Ergebnis |
|---|---|
| 300 Netze, Zeit 4000 (207 gemischt mit und ohne Geburten, 199 ohne jede Selbstansteckung, 144 anfangs ohne Empfängliche) | 298 eingependelt, 2 klingen langsam ab, keines schwingt weiter |
| Funktion aus der Skizze, Σ v_i U_i + W, an denselben Netzen | fällt. Größter einzelner Anstieg 0,14 % des gesamten Abfalls |
| 60 Netze bis Zeit 1000 mit halbem Zeitschritt | größter Anstieg sinkt von 0,5 % auf 0,1 %, passt zu einem Fehler des Zeitschritts |
| Kontrolle: 100 Netze mit fast fester Schutzdauer (20 Abschnitte, nicht vom Satz erfasst) | 19 pendeln sich nicht ein, mindestens 11 davon schwingen unvermindert weiter. Die Suche hätte Wellen also gefunden |

## 5. Grenzen dieser Prüfung

- `Settling` und `ExactlyOneCourse` sind nicht bewiesen, `ConstantCourse` ist nur von Hand geprüft.
- Die Lean-Proben `onePopulation`, `settling_one` und `exampleTheorem` benutzen Sätze aus PR 371. Den habe ich nicht gelesen, Lean hat ihn hier aber übersetzt.
- Der Verfasser darf die Lean-Proben übernehmen. Dann muss sie eine andere Sitzung prüfen, nicht diese.
- Den Beweis für beliebige Schutzverläufe mit invarianten Maßen (`schutzverlauf-klasse/SATZ.md`) habe ich nur zum Vergleich gelesen.

## 6. Nachrechnen

Stand `9d7c0cc`, `Statement.lean` nach `lean/SIRS/InfectionNetwork/`. In `lean/`: `lake build SIRS.InfectionNetwork.Statement SIRS.InfectionAge.Main SIRS.InfectionAge.Controls SIRS.Global.Main SIRS.TwoStage.Reduction` ohne Fehler, `python3 -I scripts/source_check.py .` meldet nichts. Dann `code/PrueferCheck.lean.txt` als `.lean` mit `lake env lean` (Ausgabe `PrueferCheck.txt`). Simulation: `g++ -O3 -march=native sim.cpp -o sim`, Aufrufe und Ausgaben in `code/sim.txt`.
