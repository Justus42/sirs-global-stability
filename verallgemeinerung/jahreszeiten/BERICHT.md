# Was machen Jahreszeiten mit den Epidemiewellen?

Stand 24.12.2026, Claude Opus 5.6. Literatur und Rechnung, **kein Prüfurteil, kein Beweis, kein Lean**. Kein Mathematiker hat das geprüft.
Zeichen: [V] Volltext, [T] Teile, [A] nur Abstract oder Suchauszug, [E] eigene, ungeprüfte Überlegung, [N] eigene Rechnung (Numerik ist ein Hinweis, kein Beleg).

## 1. Antwort

1. **Stellt sich ein einziger Jahresrhythmus ein, egal wie man startet? Im Allgemeinen nein [N].** Bei grippeähnlichen Raten und nur ±5 % Schwankung der Ansteckung gibt es zwei stabile Rhythmen.
   90 % der gerechneten Starts enden in einer kleinen Welle jedes Jahr, 10 % in einer fünfmal so hohen Welle alle fünf Jahre (Abbildung oben). Bei diesen Raten ist das ein schmales Fenster (etwa ±4 bis ±7 %), von ±8 bis ±18 % fand ich nur den Jahresrhythmus. Der Netzsatz überträgt sich also nicht einfach auf Jahreszeiten.
2. **Ab welcher Stärke kommen mehrjährige oder unregelmäßige Wellen? Das hängt an einer Zahl [N].** Gemeint ist die Eigenperiode: der Abstand der abklingenden Wellen, den die Krankheit ohne Jahreszeiten hätte, T0 = 2π·√(Ansteckungsdauer · Schutzdauer / (R0 − 1)).
   - T0 unter etwa 0,75 Jahren (Covid-ähnlich: kurzer Schutz, hohes R0): fast immer nur ein Jahresrhythmus, selbst bei voller Schwankung. Ausnahmen: 3 von 65 zufälligen Ratensätzen, und keine davon bei ±10 %.
   - Dazwischen: Übergang, bei ±10 % meist noch jährlich, bei ±30 % oft nicht mehr.
   - T0 über etwa 1,3 Jahren (Grippe-ähnlich): In den Grippe-Beispielen mit R0 bis 2 kommen mehrjährige Wellen schon ab 1 bis 5 % Schwankung, unregelmäßige ab 5 bis 30 %.
   - T0 über etwa 2,5 Jahren: Der Jahresrhythmus wird wieder häufiger, und der Start entscheidet oft mit. Das kommt auch bei kürzerer Eigenperiode vor, dort seltener.
3. **Impfen senkt in den gerechneten Fällen den Durchschnitt fast proportional, verlängert aber die Eigenperiode [N].** Dadurch kann aus einem Jahresrhythmus ein Zweijahresrhythmus werden und bei mehr Impfung wieder ein Jahresrhythmus. Der Gipfel sinkt insgesamt, kann dazwischen aber leicht steigen (Beispiel: 2,7 auf 2,8 %).
4. **Mehrere Städte: keine einfache Regel [N].** In den 30 gerechneten Zufallsnetzen war das Netz öfter rein jährlich als eine Stadt allein. Es geht aber auch umgekehrt: Zwei stark verbundene Städte, jede allein rein jährlich, schwingen zusammen im Zweijahresrhythmus.
   Bei gleichen Städten überleben beide Rhythmen die Kopplung. Eindeutigkeit gilt also auch im Netz nicht allgemein.
5. **Ist das bekannt? Das Bild im Wesentlichen ja,** seit den 1980er Jahren: mehrere stabile Rhythmen, Chaos, Resonanz bei Grippe, Impfen als Auslöser von Übergängen. Einen Lean-Beweis zu jahreszeitlichen Epidemiemodellen habe ich in öffentlichen Repos nicht gefunden.
6. **Welche Aussage wäre erreichbar?** Für ganz schwache Schwankung: genau ein Jahresrhythmus, der alle Starts anzieht, für das ganze Netz. Der Weg ist ein bekanntes Rezept.
   Wie schwach „schwach“ sein muss, sagt der Satz nicht, und bei grippeähnlichen Raten sind es laut Rechnung höchstens 1 bis 5 %.

**Empfehlung: Nein** zu einem vollen Beweis oder einem Lean-Bau. Der erreichbare Satz stimmt vermutlich, ist aber absehbar und deckt gerade die interessanten Krankheiten nicht ab. Nützlich ist die Einsicht selbst: Vor einer Aussage „die Welle kommt jedes Jahr“ sollte man T0 ausrechnen.

![Jahreszeiten](results/jahreszeiten.png)

Oben: dieselben Raten, dieselben Jahreszeiten, zwei Starts, gezeigt lange nach dem Start (4,8 Tage ansteckend, 10 Jahre Schutz, R0 = 1,3, ±5 %).
Unten: 200 zufällige Ratensätze, je acht Starts. Gezählt ist ein Ratensatz, sobald mindestens ein Start nicht im reinen Jahresrhythmus endet.

## 2. Modell

- SIRS: Wer sich ansteckt, ist im Mittel L ansteckend, danach voll geschützt, der Schutz geht im Mittel nach D verloren (beides exponentiell). Impfung: Empfängliche werden mit fester Rate geschützt, der Impfschutz hält so lange wie der nach Infektion.
- **Jahreszeit:** Die Ansteckungsrate schwankt wie 1 + ε·cos(2πt), t in Jahren. „±10 %“ heißt ε = 0,1. Netz: jede Stadt mit eigenen Raten, dazu Ansteckung von außen, auch mit entgegengesetzten Jahreszeiten.
- **SAIRS** (erst ohne, dann mit Symptomen) ist nur in einem Beispiel gerechnet, alles andere mit einer Stufe.
- **Rhythmus:** Zustand jeweils zum gleichen Datum. „k Jahre“ heißt, er wiederholt sich erst nach k Jahren. „Unregelmäßig“ heißt hier nur: keine Wiederholung bis 24 Jahre gefunden. Das kann Chaos sein, eine längere Periode oder ein noch nicht fertiges Einschwingen.
- **Starts:** Anteil Infizierter von 10⁻¹² bis 0,5 (logarithmisch gleichverteilt), Anteil Geschützter beliebig. Nicht nur nahe am Gleichgewicht.
- **Es fehlen:** Zufall und Aussterben, neue Varianten, Geburten, Altersgruppen, Schulferien, allmähliches Nachlassen des Schutzes, Impfkampagnen zu festen Zeiten.
- **Die Raten sind Beispiele,** angelehnt an die Quellen in `../wellen-impfung/BERICHT.md`, Abschnitt 5. Wie stark die Ansteckung wirklich schwankt, habe ich nicht recherchiert.
  Die 10 Tage bei RSV sind meine Annahme. Die Quellen dort nennen 4,5 Tage Ausscheidung und 7,5 Tage Abstand zwischen Fällen.

## 3. Ergebnisse [N]

**Zwei Rhythmen bei gleichen Raten** (`results/check.txt`, 400 Starts)

| Rhythmus | Anteil der Starts | Mittel infiziert | Gipfel | Tal |
|---|---|---|---|---|
| jedes Jahr | 90 % | 0,030 % | 0,052 % | 0,014 % |
| alle 5 Jahre | 10 % | 0,030 % | 0,263 % | 0,0004 % |

Beide sind mit einem zweiten Rechenverfahren bestätigt: Der Zustand kehrt auf 10⁻¹⁴ genau zurück, kleine Störungen klingen ab (Faktor 0,94 in einem Jahr, 0,72 in fünf Jahren). Der Anteil der Starts hängt von meiner Wahl der Startwerte ab und ist keine Wahrscheinlichkeit.

**Schmales Fenster** (`results/recheck.txt`, je 96 Starts): Andere Ausgänge als jährlich gab es bei ±4, 5, 6 und 7 %, keine bei ±8 bis ±18 %, wieder welche bei ±20 %. Die Prüfung fand vereinzelt unregelmäßige Starts schon ab ±16 %.

**Kleinste Schwankung mit mehrjährigem Rhythmus** (`results/thr_*.txt`). Verfolgt von großer zu kleiner Schwankung. Es ist die kleinste **gefundene**, eine noch kleinere kann es geben.

| Krankheit, etwa | Ansteckend | Schutz | R0 | mehrjährig ab |
|---|---|---|---|---|
| Covid | 7 Tage | 0,75 bis 3,2 Jahre | 3 bis 8,2 | nie, außer Schutz 3,2 Jahre und R0 = 3: ab 16 % |
| Grippe | 4,8 Tage | 3,5 bis 10 Jahre | 1,3 bis 2 | 1 bis 5 % |
| Grippe | 4,8 Tage | 3,5 bis 10 Jahre | 3 | 2 bis 13 % |
| RSV | 10 Tage | 0,5 bis 1 Jahr | 1,5 bis 5 | nie, außer Schutz 1 Jahr und R0 = 1,5: ab 17 % |
| RSV | 4,5 bis 10 Tage | 0,5 bis 1 Jahr | 1,2 | in allen neun Kombinationen, ab 6 bis 28 % |
| saisonale Coronaviren | 7 Tage | 0,75 bis 1 Jahr | 1,5 bis 3 | R0 = 1,5: ab 15 bis 25 %; R0 = 2: nie bzw. ab 63 %; R0 = 3: nie |
| saisonale Coronaviren | 7 Tage | 2 Jahre | 1,5 bis 3 | R0 = 1,5: ab 5 %; 2: ab 13 %; 3: ab 37 % |

- **„Nie“** heißt: aus keinem gerechneten Start, bis ±50 % verfolgt und bei 60, 70, 80, 90 und 100 % nachgerechnet (`results/recheck.txt`).
- **RSV:** [Weber u. a. 2001](https://doi.org/10.1016/s0025-5564%2801%2900066-9) schätzen R0 = 1,2 bis 2,1. In diesem Bereich entscheidet der genaue Wert: Bei 1,2 kommen mehrjährige Wellen, bei 2,1 fand ich bis ±50 % keine.
- **Sehr tiefe Täler:** Bei stärkerer Schwankung fallen die mehrjährigen Wellen der Grippe oft weit unter eine Person auf der Erde. In Wirklichkeit wäre die Infektion dort erloschen und müsste neu eingeschleppt werden. Diese Fälle sind Mathematik, keine Vorhersage.
- Bei langem Schutz und kleinem R0 bleibt der Jahresrhythmus selbst örtlich stabil, während andere Starts anderswo landen (`results/scan_7.txt`). Wer nur nahe am Gleichgewicht sucht, übersieht das. Der eine Eintrag `nan` dort (R0 = 8, Schutz 5 Jahre) heißt: Verfolgung abgebrochen, nicht instabil; alle Starts endeten jährlich.

**Die Eigenperiode sortiert die Fälle** (`results/summary.txt`, 200 zufällige Ratensätze, je acht Starts). Anzahl der Sätze, in denen mindestens ein Start nicht im Jahresrhythmus endet:

| T0 in Jahren | Ratensätze | ±10 % | ±30 % | ±60 % | ±100 % |
|---|---|---|---|---|---|
| unter 0,5 | 38 | 0 | 1 | 0 | 0 |
| 0,5 bis 0,75 | 27 | 0 | 1 | 2 | 2 |
| 0,75 bis 1,25 | 40 | 2 | 17 | 20 | 20 |
| 1,25 bis 1,75 | 23 | 13 | 20 | 21 | 21 |
| 1,75 bis 2,5 | 30 | 20 | 29 | 30 | 30 |
| 2,5 bis 3,5 | 18 | 11 | 14 | 15 | 15 |
| über 3,5 | 24 | 2 | 7 | 8 | 11 |

Dass manche Starts jährlich enden und andere nicht, kam in dieser Stichprobe (ab ±10 %) unter T0 = 1,75 nicht vor, ab 2,5 oft. **Vom Start abhängen kann es trotzdem auch darunter** (`results/recheck.txt`, je 48 Starts):

| Ansteckend | Schutz | R0 | T0 | Schwankung | Ausgang |
|---|---|---|---|---|---|
| 4,09 Tage | 1,593 Jahre | 2,207 | 0,76 | ±30 % | 3 Jahre (23), 6 Jahre (2), unregelmäßig (23) |
| 4,8 Tage | 3,5 Jahre | 2 | 1,35 | ±5 % | 1 Jahr (39), 2 Jahre (9) |
| 4,8 Tage | 5 Jahre | 2 | 1,61 | ±3 % | 1 Jahr (28), 2 Jahre (20) |
| 4,8 Tage | 10 Jahre | 3 | 1,61 | ±3 % | 1 Jahr (20), 2 Jahre (28) |


- **Als Satz taugt die Schwelle 0,75 nicht.** Drei Ausnahmen mit T0 zwischen 0,49 und 0,69 Jahren. Eine genauer (`results/exception.txt`): 3,06 Tage, Schutz 0,67 Jahre, R0 = 1,942, T0 = 0,49 Jahre. Bei 25 und 30 % Schwankung kommt ein Zweijahresrhythmus, darunter und darüber nicht. T0 ist nahe einem halben Jahr, das passt zu einer Resonanz [E].
- „Mehr Schwankung, mehr Unordnung“ stimmt also auch nicht immer.

**Impfen** (`results/vacc_*.txt`). Beispiel saisonale Coronaviren, 7 Tage, Schutz 1 Jahr, R0 = 2, Schwankung ±20 %. Impfrate als Anteil der Rate, die ausrottet:

| Impfrate | T0 (Jahre) | Rhythmus | Mittel | Gipfel |
|---|---|---|---|---|
| 0 | 0,87 | 1 Jahr | 0,95 % | 6,2 % |
| 0,2 | 0,97 | 1 Jahr | 0,77 % | 4,2 % |
| 0,4 | 1,12 | 1 Jahr | 0,58 % | 2,7 % |
| 0,6 | 1,38 | **2 Jahre** | 0,38 % | **2,8 %** |
| 0,8 | 1,95 | **2 Jahre** | 0,19 % | 1,1 % |
| 0,9 | 2,75 | 1 Jahr | 0,10 % | 0,3 % |

- **Covid-ähnlich** (R0 = 3 und 5): Bei ±10 und ±20 % bleibt der Jahresrhythmus bei jeder gerechneten Impfrate. Bei R0 = 5 und hoher Impfrate kommen ab etwa 40 % Schwankung andere Rhythmen vor, ohne Impfung nicht.
- **Grippe-ähnlich** (R0 = 2, Schutz 5 Jahre): Ohne Impfung sind die Wellen bei ±10 % unregelmäßig, mit Gipfel um 2,9 %. Bei 60, 65 und 80 bis 95 % der ausrottenden Rate endeten alle 48 Starts jährlich, dazwischen nicht: bei 70 % kommen auch 3 und 12 Jahre vor (26 von 48 Starts), bei 75 % auch 12 Jahre (6 von 48).
  Impfen senkt hier die Höhe der Wellen, macht den Rhythmus aber nicht durchgehend jährlich.
- **Grund [E]:** Mit Impfrate ν wird T0 zu 2π/√(γ(δ(R0 − 1) − ν)), mit Heilungsrate γ und Verlustrate δ. T0 wächst also mit der Impfung. Es ist nur eine Näherung für den Abstand der Wellen: Ganz nahe an der Ausrottung schwingt das Modell ohne Jahreszeiten gar nicht mehr. Eine Krankheit mit kurzer Eigenperiode wandert dabei durch den empfindlichen Bereich.

**Mehrere Städte** (`results/summary_cities.txt`, 30 Netze mit 2 bis 5 verschiedenen Städten, 0,1 bis 28 % Ansteckung von außen, sechs Starts):

| Schwankung | Städte, die allein nicht rein jährlich sind | Netze, die nicht rein jährlich sind | Netze, deren Städte allein alle jährlich sind |
|---|---|---|---|
| ±5 % | 11 von 103 (11 %) | 0 von 30 | 21 |
| ±15 % | 39 von 103 (38 %) | 5 von 30 (17 %) | 8 |
| ±30 % | 50 von 103 (49 %) | 11 von 30 (37 %) | 3 |

- Jede Stadt bekam 12 Starts, jedes Netz nur 6. Der Vergleich ist also etwas zugunsten der Netze verzerrt.

- In den Netzen der letzten Spalte blieb auch das Netz jährlich. Das sind wenige Fälle, und **als Regel ist es falsch** (`results/recheck.txt`): Zwei Städte mit je 48 % Ansteckung aus der anderen, ±30 %, 7,3 Tage, Schutz 1,2 Jahre, R0 = 3,3 (T0 = 0,64) und 9,4 Tage, Schutz 11 Jahre, R0 = 1,45 (T0 = 5,0).
  Allein enden je 48 von 48 Starts jährlich, zusammen alle 48 im Zweijahresrhythmus. Das Beispiel stammt aus der Prüfung (`pruefungen/pr-186.md`). Naheliegend ist, dass die Kopplung eine kurze und eine lange Eigenperiode zu einer mittleren mischt [E].
- Zwei verschiedene Jahresrhythmen im selben Netz habe ich nicht gefunden. Das ist nur ein Hinweis, die Zahl der Starts ist klein.
- Entgegengesetzte Jahreszeiten (Nord- und Südhalbkugel) brachten keine neue Art von Verhalten, nur etwas mehr Zweijahresrhythmen (4 statt 1 bei ±15 %, 7 statt 4 bei ±30 %, je 15 Netze).
- **Gleiche Städte** (`results/equal_cities.txt`): Der Fall mit zwei Rhythmen behält beide in 2 und 4 Städten bei 1 und 10 % Ansteckung von außen, die Städte laufen am Ende im Gleichtakt. Bei 0,1 % fand sich aus 40 gemischten Starts nur der Jahresrhythmus. Der andere besteht aber weiter: Nahe am Gleichtakt gestartet blieb er in 16 von 16 Läufen, bei 0,01 % in 14 von 16 (`results/recheck.txt`, zwei Städte).
- **Mit zwei Infektionsstufen (SAIRS):** Im selben Beispiel fand sich nur der Jahresrhythmus. Bei R0 = 1,6 und 2 kommen aber auch hier schon bei ±5 % verschiedene Rhythmen nebeneinander vor.

## 4. Was bekannt ist

| Arbeit | Inhalt | Bedeutung für uns |
|---|---|---|
| [Smith 1983](https://doi.org/10.1007/BF00305758) [A] | SIR mit Jahreszeit: mehrere stabile mehrjährige Rhythmen zugleich, bewiesen | Punkt 1 ist der Art nach seit 40 Jahren bekannt |
| [Dushoff u. a. 2004](https://doi.org/10.1073/pnas.0407293101) [V] | Grippe, SIRS: Schwankung von 2 bis 4 % wird durch Resonanz stark vergrößert. **Dieselbe Formel für T0** | Unsere Kennzahl ist nicht neu. Dort höheres R0 (4 bis 16), T0 zwischen 0,4 und 1,5 Jahren, jährliche Wellen |
| [Keeling, Rohani, Grenfell 2001](https://doi.org/10.1016/S0167-2789%2800%2900187-1) [T] | SIR mit Schulferien: Anhang A skizziert, dass bei sehr kleiner Schwankung genau ein Jahresrhythmus alles anzieht. Röteln: 1- und 5-Jahres-Rhythmus nebeneinander | **Der Satz für schwache Schwankung steht dort für eine Stadt ohne Schutzverlust schon, als Skizze.** Die Autoren halten kleine Schwankung für praktisch wenig wertvoll |
| [Earn u. a. 2000](https://doi.org/10.1126/science.287.5453.667) [V] | Masern: Geburten und Impfungen verschieben die mittlere Ansteckung und lösen so Übergänge zwischen Rhythmen aus | Punkt 3 ist der Art nach bekannt, dort bei lebenslangem Schutz |
| [Katriel 2013, arXiv 1307.5050](https://arxiv.org/abs/1307.5050) [V] | Ein Jahresrhythmus existiert genau dann, wenn R0 > 1. Er muss nicht stabil sein | Existenz ist erledigt, SIRS laut Text eingeschlossen |
| González-Ramírez, Osuna, Santaella-Forero, EJDE 2015, Nr. 300 [V] | SIRS: Existenz, dazu eine Bedingung für Eindeutigkeit und globale Stabilität | Die Bedingung verlangt nach unserer Rechnung [E], dass der Schutz kürzer hält als die Ansteckung. Für echte Krankheiten leer |
| [Bai, Zhou, arXiv 1309.3666](https://arxiv.org/abs/1309.3666) [V, erste Fassung] | Ähnliches Modell, eine Stadt: schwache Schwankung gibt genau einen anziehenden Jahresrhythmus | **Von den Autoren zurückgezogen** (Fehler in Satz 3.1). Das Rezept hinter ihrem Satz 4.2 ist Standard |
| [Augeraud-Véron, Sari 2014](https://doi.org/10.1007/s00285-013-0645-y) [A] | SIR mit Schulzeit und Ferien: genau ein Jahresrhythmus **für jede Stärke** der Schwankung, daneben mehrjährige | Eindeutig heißt nicht anziehend. Für SIR ist damit laut Abstract mehr bekannt als nur schwache Schwankung |
| [„SIRS … periodic infection rate on a scale-free network“, 2022](https://doi.org/10.1142/S0218339022500243) [A] | Laut Suchauszug: Für R0 > 1 genau ein global stabiler Jahresrhythmus im Netz | **Passt ohne Zusatzbedingung nicht zu unserer Rechnung.** Volltext nicht erreichbar, Bedingungen unbekannt. Ich behaupte keinen Fehler |
| [Eclerová u. a. 2025](https://doi.org/10.1038/s41598-025-01467-4) [T] | SIRS mit Jahreszeit und Belastung des Gesundheitswesens: Chaos, mehrere Rhythmen | Aktuelles Feld |
| [Brugnago u. a., arXiv 2311.17063](https://arxiv.org/abs/2311.17063) [T] | SEIRS: In 13,2 % der untersuchten Ebene kommen **periodische neben nicht periodischen** Verläufen vor. Untersucht sind mittlere Ansteckung und Länge der Saison, nicht Raten bei fester Jahreslänge. Auch Beispiele mit mehreren periodischen Verläufen | Verwandte Vorarbeit zu den Punkten 1 und 2 |
| [Weber u. a. 2001](https://doi.org/10.1016/s0025-5564%2801%2900066-9) [A] | RSV: jährliche und abwechselnde Muster | Echte Zweijahresmuster kommen vor |
| [Ai u. a. 2020](https://doi.org/10.1371/journal.pone.0228942) [A] | Rotaviren: Mehr Impfung machte aus einem Zweijahres- einen Jahresrhythmus | Umgekehrte Richtung, passt zur Tabelle bei hoher Impfrate |
| [Dafilis u. a. 2014](https://doi.org/10.1186/1742-4682-11-43) [A] | Schutzverlust mit Auffrischung: drei Rhythmen zugleich | Verwandter Mechanismus |

- **Neuheit:** Zum Netz mit Schutzverlust, Impfung und Jahreszeiten zusammen habe ich keine genau passende Arbeit gefunden. Das ist keine Aussage über Neuheit, denn die Suche hat Lücken.
- **Lean:** Suche im öffentlichen Code auf GitHub nach „seasonal“, „periodic“, „subharmonic“, „periodically forced“ mit Epidemiebegriffen. Kein Satz zu Epidemien mit Jahreszeiten. Es gibt SIRS mit festen Raten, etwa in google-deepmind/formal-papers-2023 (arXiv 2304.12864, eine Stadt). Beurteilt nach Suchtreffern und Dateinamen, nichts davon übersetzt.
- **Suchweg:** alphaXiv, PubMed (daher die meisten Abstracts), Websuche, GitHub-Suche. MathSciNet, zbMATH und Google Scholar habe ich nicht durchsucht.

## 5. Erreichbare Aussagen

| Aussage | Aufwand | Wert |
|---|---|---|
| **(a) Schwache Schwankung.** Zu jedem Netz mit R0 > 1 gibt es ein ε0 > 0, sodass für jede Schwankung unter ε0 genau ein Jahresrhythmus alle infizierten Starts anzieht | Hand: kurz, mit bekannten Sätzen (Smith, Waltman 1999, Störung eines global stabilen Gleichgewichts, dazu gleichmäßige Persistenz). Es braucht örtlich exponentielle Stabilität: für das SIRS-Netz in `../geschwindigkeit/SATZ.md`, für SAIRS fehlt sie. Lean: groß, die Werkzeuge müssten wohl erst gebaut werden | Gering. Kein Wert für ε0, für Grippe höchstens wenige Prozent, für eine Stadt ohne Schutzverlust schon skizziert |
| **(b) Beliebige Schwankung** unter einer Bedingung an die Raten | Für sehr kurzen Schutz vorhanden. Für den Covid-Bereich kenne ich keinen Ansatz, und die naheliegende Schwelle T0 < 0,75 stimmt laut Rechnung nicht | Wäre der nützlichste Satz, aber offen und unsicher |
| **(c) Zwei Rhythmen streng nachweisen,** für ein festes Beispiel, mit Intervallrechnung | Mittel: in einer Stadt nur zwei Größen, zwei Punkte, beide stabil | Mäßig. Zeigt, dass der Netzsatz mit Jahreszeiten falsch wird. Das Phänomen ist seit Smith 1983 bekannt |

Keine der drei Aussagen ist hier bewiesen, alle sind **vermutet**. (a) halte ich für sicher erreichbar [E]. Falls doch etwas gebaut werden soll, wäre (c) das ehrlichste Gegenstück zum Netzsatz. Als Satz im Netz-Eintrag reicht aus meiner Sicht: „Raten sind zeitlich fest, Jahreszeiten sind nicht enthalten.“

## 6. Kontrollen und Fehler unterwegs

`run_all.sh` erzeugt alles neu, etwa 13 Minuten auf vier Kernen.

| Kontrolle (`results/controls.txt`) | Ergebnis |
|---|---|
| Bekannte Verläufe aus Katriel 2013, Abb. 1 (SIR, R0 = 19,97): ±10 % jährlich; 21, 30, 45 % zwei Jahre; 60 % vier Jahre | alle getroffen |
| dort ±70 % „chaotisch“ | **Abweichung:** hier vier Jahre, sehr langsam einschwingend. Chaos (positiver Lyapunov-Exponent) finde ich in den gerechneten Punkten von 80 bis 100 %. Ursache ungeklärt, vielleicht zu kurze Rechnung dort oder leicht andere Raten |
| Ohne Jahreszeit muss alles ins Gleichgewicht laufen (200 Ratensätze, je 4 Starts, Infizierte ab 10⁻¹²) | 0 Fehler |
| Zweites Rechenverfahren, 40 Zufallsfälle, 20 Jahre | größter Unterschied 0,2 %, im extremsten ersten Ausbruch |
| Netzprogramm gegen Stadtprogramm | Unterschied 10⁻¹⁴ |

- **Fehler, den ich selbst gemacht hatte:** Eine sehr langsam abklingende Schwingung wurde zuerst als mehrjähriger Rhythmus gezählt. Das zweite Rechenverfahren hat es aufgedeckt. Danach habe ich die Zählung geändert und alle Ergebnisse neu gerechnet.
- **Nach der Prüfung berichtigt** (`pruefungen/pr-186.md`, Prüfer: andere Sitzung, dasselbe Modell): Impfen bei Grippe, Abhängigkeit vom Start unter T0 = 1,75, Aussage zu mehreren Städten, schmales Fenster im Hauptbeispiel, zwei Quellenangaben, RSV und die Abbildung. Die Befunde habe ich mit meinem Programm nachgerechnet (`recheck.py`).
- **Eine Zahl der Prüfung konnte ich nicht bestätigen:** Im Beispiel mit zwei Städten nennt sie 57 von 100 Starts jährlich, bei mir sind es null. Ihr Netzprogramm zählt abgebrochene Läufe (Ergebnis „keine Zahl“) als jährlich, ich habe es laufen lassen und das gesehen. Ihre übrigen Netzzahlen übernehme ich deshalb nicht.
  Mein Netzprogramm hatte dieselbe Lücke in der Zählung. Mit eingebauter Abfrage neu gerechnet blieben alle Netzergebnisse gleich, kein Lauf brach ab.

**Vorfall fürs Logbuch:** Am 24.12.2026 gegen 05:58 Uhr UTC lehnte der Sicherheitsfilter der Websuche eine Literaturanfrage zu mehreren Bevölkerungen mit entgegengesetzten Jahreszeiten, Chaos und Impfung ab (Kennzeichen „bio“). Ich habe die Anfrage nicht umformuliert. Dieser Teil der Literatur ist deshalb schlechter abgedeckt.
