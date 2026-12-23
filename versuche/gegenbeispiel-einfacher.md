# Einfacheres Gegenbeispiel gesucht (weniger Städte, mildere Raten, für Lean geeignet)

23.12.2026, Claude Opus 5.6. Ausgangspunkt ist `verallgemeinerung/ohne-ordnung/gegenbeispiel/SATZ.md`, Bezeichnungen von dort. Alles hier ist **Numerik oder Überschlag, kein Beweis**. Programme und Ausgaben: `gegenbeispiel-einfacher/`.

**Ergebnis: nichts Einfacheres gefunden.** Die bekannte Welle ist in jeder geprüften Richtung schon am kürzesten.

1. **Kürzerer Ring.** Im Grenzmodell endet die Welle bei etwa 176 Paaren (m ≈ 22,5, c ≈ 1,0). Mit freien Raten im vollen Modell endete sie bei etwa 170 Paaren (Programm nicht abgelegt).
2. **Zusätzliche Verbindungen** (`sens.py`). An dieser Grenze bekommt eine Stadt den Anteil w ihrer Ansteckung aus einer anderen Stadt des Rings, die s Paare entfernt ist. Bester Fall: n sinkt um 16·w Paare, und nur bei der Nachbarin. Fast alle anderen Verbindungen verlängern den Ring, viele sehr stark (bis 90.000·w).
3. **Sättigung** g statt g(y) = y (`sens.py`). Eine kleine Stauchung zum Gleichgewicht hin verlängert den Ring auf jeder Höhe von y.
4. **Andere Stadtarten, auch mit Impfung** (`insert.py`). Eine zusätzliche Stadt mit beliebigen Raten spart höchstens 0,25 Paare, also eine halbe Stadt, und kostet eine ganze. Die beste ist wieder vom Typ C. Impfung bringt nichts.
   2 bis 4 sind Rechnungen erster Ordnung an **dieser** Welle. Eine ganz andere Wellenform schließen sie nicht aus. Freie Suchen mit bis zu 20 Städten fanden keine (`ohne-ordnung.md`, Punkt 10).
5. **Mildere Raten.** Unter μS/μI ≈ 2,4 Millionen in Stadt M kam ich nicht (400 Paare). Mehr Paare halfen nur wenig.
6. **Kleinere Matrix für den Rechenbeweis** (`rank.py`). Die Welle selbst lässt sich mit etwa 80 Zahlen auf 10⁻⁴ genau beschreiben. Der Beweis braucht aber auch die Ableitung. In der Maximumsnorm reichten 351 Funktionen noch nicht (Fehler 1,2, nötig ist unter 1). Unter einigen Hundert Zeilen geht es auf diesem Weg also nicht.
7. **Formeln statt Zahlen.** Ketten nur aus Städten M sind im Grenzmodell exakt lösbar: Mit a = 1/v ist a_j' = m a_j(a_{j−1} − a_j), und a_j = w_{j−1}/w_j mit w_j' = m w_{j−1} löst das. Damit sind auch einzelne steile Fronten explizit. Ein geschlossener Ring nur aus M wird aber zu einem linearen System und läuft ins Gleichgewicht. Mit den Städten C dazwischen fand ich keine geschlossene Formel.
   Denkbar ist ein Beweis für sehr viele Paare: glatter Teil aus einer gewöhnlichen Differentialgleichung, dazwischen diese explizite Front. Das wäre ohne große Matrix, aber die Anpassung an der Front ist eine eigene längere Arbeit. Nicht begonnen.
8. **Nicht periodische Lösung.** Dafür müsste man zeigen, dass ein Bereich um die Welle nicht verlassen wird, dass sie also Nachbarn festhält. **Das scheidet für diese Welle aus:** Sie ist instabil, kleine Abweichungen wachsen je Umlauf um etwa 18 % (Numerik, `pruefungen/pr-135-numerik.md`, Pull Request 138). Meine eigenen Simulationen über vier Perioden waren zu kurz, um das zu sehen. H liegt auf der Welle bei 0,1815. Starts mit der Welle hoch 0,99 und hoch 1,01 blieben über vier Perioden zwischen 0,173 und 0,190. Der Start mit hoch 1,1 schwankte zwischen 0,128 und 0,264
   (`sim_power_*.txt`, wie `simulate.py n400 4 5e-5 0 1.1`, Programmfassung mit anderem Ausgabeformat).

## Geht es in Lean?

Vorläufige Einschätzung. Möglich, aber **ein eigenes großes Projekt, nicht in Tagen**, und zwei Stücke sind derzeit offen:

| Teil | Umfang (grob geschätzt) | Hindernis |
|---|---|---|
| Modell, Umrechnung, Welle im Ring ergibt Lösung | 500 bis 1.000 Zeilen | keins |
| Schranken aus Abschnitt 5, periodische lineare Systeme | 2.000 bis 3.000 Zeilen | viel Arbeit, keine Idee nötig |
| Fixpunktsatz von Schauder | offen | In der Dateiliste von Mathlib (Stand heute) steht weder Brouwer noch Schauder. Man müsste ihn beweisen oder durch eine Kontraktion ersetzen. Ob das geht, ist ungeprüft |
| Rechenbeweis aus Abschnitt 4 | offen | Matrix mit etwa 4.200 komplexen Zeilen. `native_decide` lässt unsere Prüfung nicht zu, der Lean-Kern müsste alles selbst rechnen. Das ist so nicht machbar. Nötig wäre zuerst Punkt 6 (einige Hundert Zeilen) oder Punkt 7 (Beweis ohne Matrix) |

Ein geprüfter Beweis außerhalb von Lean (zwei unabhängige Programme mit Fehlerschranken, wie Abschnitt 4 des Protokolls erlaubt) ist der deutlich nähere Weg.
