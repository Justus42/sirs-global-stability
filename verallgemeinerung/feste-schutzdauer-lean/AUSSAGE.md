# Aussage: Hält der Schutz bei allen gleich lang, gibt es Dauerwellen

Stand 27.12.2026, Claude Opus 5.6 (KI). Datei: `lean/SIRS/FixedProtection/Statement.lean`. Alle fünf Aussagen sind in Lean bewiesen (`Main.lean`, `Compare.lean`), ohne Lücken und nur mit den drei üblichen Axiomen. Eine andere Sitzung hat den Beweis geprüft, bestanden (`pruefungen/pr-393.md`). Status **geprüft**: Der volle GitHub-Lauf zu PR 410, der diesen Beweis enthält, ist grün, gemergt als `0082185`. Die Aussage selbst hat eine andere Sitzung vor dem Beweis gelesen (PR 385). Ihre vier Hinweise zu den Erklärungstexten sind hier und in den Kommentaren der Lean-Datei eingearbeitet, der Lean-Code der gelesenen Aussage ist bis auf eine Zeile unverändert: `past_fits` in `IsWave` kam nach dem Lesen dazu. Beweis: `BEWEIS.md`.

**Neuheit wird nicht behauptet** (Belege und Lesestand in `../../literatur/2026-12-27_feste-schutzdauer-wellen.md`):

- Dass es in dieser Modellklasse Dauerwellen gibt, ist seit Diekmann und Montijn 1982 bekannt, siehe auch Gripenberg 1980 und Hethcote, Stech und van den Driessche 1981 (diese beiden nicht im Original gelesen). Gonçalves, Abramson und Gomes 2011 rechnen genau dieses Modell numerisch.
- Auch die Formel für die Welle ist bekannt: als wandernde Welle des Volterra-Gitters, mit elliptischen Funktionen, dort auf Veselov 1987 zurückgeführt (nicht im Original gelesen), nachzulesen bei Petrera, Pfadler und Suris 2014 und Berntson 2017.
- Die Verbindung der beiden wurde nicht gefunden. Das heißt nicht, dass sie neu ist.

## Das Beispiel

Jeder ist genau eine Zeiteinheit lang ansteckend, immer gleich stark, danach eine feste Zeit immun und dann auf einen Schlag wieder ganz empfänglich. Keine Geburten, keine Todesfälle. `r` ist die Zeit von der Ansteckung bis zum Ende des Schutzes, also 1 ansteckend und `r − 1` immun.

Beispiel (gerechnet, nicht in Lean): r ≈ 2,314 und R0 ≈ 3,371, also zum Beispiel 10 Tage ansteckend und danach rund 13 Tage immun. Alle 33 Tage wiederholt sich dieselbe Welle. Empfänglich sind abwechselnd 21 % und 41 %, im Gleichgewicht wären es 30 %.

## Modell

Dieselben Gleichungen wie beim SIRS-Satz (`SIRS.InfectionAge`, ohne Geburten und Todesfälle), nur ist die Wahrscheinlichkeit `Q a`, zur Zeit `a` nach der Ansteckung noch geschützt zu sein, jetzt frei wählbar:

- Empfänglich ist, wen keine frühere Ansteckung mehr schützt: S(t) = 1 − ∫ Q(t−s)·(Neuansteckungen zur Zeit s) ds.
- Ansteckungskraft: F(t) = ∫ lam(t−s)·(Neuansteckungen zur Zeit s) ds. Neuansteckungen nach dem Start sind S·F, davor eine vorgegebene Vergangenheit `J₀`.
- **SIRS-Satz:** Q = `stillProtected`, zwei Abschnitte mit zufälliger, exponentiell verteilter Dauer. **Hier:** Q = 1 bis zur Zeit `r`, danach 0.

Die Vergangenheit ist zulässig, wenn sie messbar, nicht negativ und beschränkt ist und am Anfang höchstens alle geschützt sind.

## Aussagen

> **`WavesExist`.** Zu jeder ganzen Zahl n ≥ 1 und jedem q gibt es ein r > 2n − 1, ein R0 > 1 und eine zulässige Vergangenheit, nach der sich dieselbe Welle für immer wiederholt, mit der Periode (r + 1)/n. Ob das die kleinste Periode ist, sagt der Satz nicht. Auch die Ansteckungen in der Vergangenheit, in der letzten Zeit r vor dem Start, sind die derselben Welle (`past_fits`). Der höchste Wert von S und der von F ist mindestens q-mal so groß wie der niedrigste. S und F bleiben immer positiv und haben keinen Grenzwert, laufen also in kein Gleichgewicht.

> **`WaveInNumbers`.** Eine solche Welle gibt es mit r zwischen 2,2 und 2,4, R0 zwischen 3,2 und 3,6 und mindestens 1,5-fachem Unterschied.

> **`OnlyTheDistributionMatters`.** Nimm irgendeine solche Welle und lass gleich: den **mittleren** Ansteckungsverlauf, damit R0, die mittlere Schutzdauer r und die Zahl der Ansteckungen zu jeder früheren Zeit. Ersetze nur die feste Schutzdauer durch die des gewöhnlichen SIRS (zwei zufällige Abschnitte, im Mittel je r/2). Dann ist die Vergangenheit immer noch zulässig, es gibt einen Verlauf, und jeder läuft ins Gleichgewicht: S gegen 1/R0, F gegen (R0 − 1)/r.

Zwei Dinge ändern sich dabei zwangsläufig mit:

- **Wer wie viele ansteckt.** Bei fester Schutzdauer steckt jeder genau eine Zeiteinheit lang gleich stark an. Im Vergleichsmodell endet der Schutz bei manchen schon vorher (im Beispiel bei 21 %, gerechnet). Sie stecken danach niemanden mehr an, also müssen die übrigen im Mittel stärker anstecken. Gleich ist nur der Mittelwert zu jeder Zeit seit der Ansteckung, und nur er kommt in den Gleichungen vor.
- **Wie viele am Anfang empfänglich sind.** Dieselben früheren Ansteckungen schützen jetzt anders lange, im Beispiel sind am Anfang 57 % statt 41 % empfänglich (gerechnet, Start am Gipfel von S). Die Ansteckungskraft am Anfang ist gleich. Ansteckungen vor der Zeit −r gibt es in der Vergangenheit nicht. Für die Welle wären sie ohne Wirkung, im Vergleichsmodell würden sie noch etwas schützen.

Dazu zwei Kontrollen:

- **`UniqueCourse`:** Die Vergangenheit legt den Verlauf fest. Die Welle ist also nicht einer von mehreren möglichen Verläufen, sondern der einzige.
- **`OrdinaryCase`:** Mit Q = `stillProtected` erfüllt jeder Verlauf des SIRS-Satzes, dessen Start aus einer Vergangenheit `J₀` stammt, genau diese Gleichungen. Beide Sätze reden also über dasselbe Modell. Der SIRS-Satz lässt noch mehr Starts zu, etwa eine Infektion von außen, wenn noch niemand geschützt ist.

## Wie künstlich ist das Beispiel?

- **Nicht künstlich:** Der Ansteckungsverlauf ist der einfachste denkbare, und R0 liegt in den gerechneten Fällen mit n = 1 zwischen 3,3 und 5.
- **Künstlich:** Alle sind exakt gleich lang ansteckend und exakt gleich lang geschützt. Bei n = 1 hält die Immunität nur rund 1,3-mal so lange wie die Ansteckung. Bei längerem Schutz (n ≥ 2) ist R0 größer als r, in den gerechneten Fällen etwa r + 1 oder mehr.
- Die Formel für die Welle passt nur zu bestimmten Paaren (r, R0). Bei drei von vier weiteren Wertepaaren, etwa r = 5 und R0 = 3, zeigt die Simulation ebenfalls Dauerwellen. Bei r = 2,2 und R0 = 3 pendelt sie sich ein (`code/results/neighbours.txt`). Bewiesen ist beides hier nicht.
- **Stabilität sagt der Satz nicht.** In der Simulation zieht die Welle bei n = 1 benachbarte Verläufe an. Bei n = 2 und n = 3 ist sie instabil: Nach einer kleinen Störung wächst die Abweichung, bis die Infektion in der Rechnung fast verschwindet (`code/results/simulate.txt`). Für den Text eines Eintrags taugt deshalb vor allem n = 1.

## Nicht enthalten

Stabilität der Welle, andere Starts, für welche r und R0 es Wellen gibt, Existenz eines Verlaufs zu jeder Vergangenheit bei fester Schutzdauer, Geburten und Todesfälle, zufällige Ansteckungsdauer mit fester Schutzdauer danach (Beispiel D in `../forien-gegenbeispiel/`), Netze.
