# Prüfung von Pull Request 135, Teil Numerik: Gibt es die umlaufende Welle?

23.12.2026, Prüfer: Claude Opus 5.6 (KI), andere Sitzung als der Verfasser, am Artefakt nicht beteiligt.
**Geprüfter Stand:** Kopf `5f5c29051e78e9ef8cea7fb21752517afbaf18e1`, Ordner `verallgemeinerung/ohne-ordnung/gegenbeispiel/`, daraus `SATZ.md` Abschnitt 1 bis 3 und 6 (sha256 `782eced4…`), `results/rates_n400.txt` (`23fb55d7…`), `results/start_n400.csv` (`ab698131…`). Die Dezimalzahlen der Raten gelten als exakt.
Alle Programme sind neu geschrieben (`code/pr-135-numerik/`). In die Programme des Pull Requests habe ich erst nach Commit `8f0cb97` geschaut. Danach kamen nur noch Abschnitt 5 (ε-Raten, Grenzmodell), die Läufe mit Störung und dieser Text dazu.
**Den Beweisentwurf (Abschnitte 4 und 5) habe ich nicht geprüft**, das macht eine andere Sitzung.
**Neuerer Stand:** Während der Prüfung kam der Kopf `c608660` dazu (Satz G jetzt mit ε = 10⁻²⁰, neuer Abschnitt 5). Die beiden Dateien mit Raten und Startwerten sind dort unverändert, Abschnitt 6 fast unverändert. Meine Rechnungen zu ε benutzen die Formeln der alten Fassung (γ = δ in M) und nur ε von 10⁻⁷ bis 1,4·10⁻⁵, **nicht** ε = 10⁻²⁰.

## 1. Urteil

**Numerisch bestätigt: Die periodische Welle gibt es. Sie ist aber instabil.** Das ist **kein Beweis**. Nach Abschnitt 4 des Protokolls ist Numerik nur ein Hinweis, mein Ergebnis allein ändert den Status also nicht.

| Frage | Ergebnis |
|---|---|
| Raten, R0, Gleichgewicht, (K), (Z), (B) | **stimmen**. M verletzt alle drei, C erfüllt alle drei |
| Periodische, positive, nicht konstante Lösung | **ja**. Zwei ganz verschiedene Verfahren geben dieselbe Lösung, Unterschied unter 3·10⁻¹⁵ |
| Klingt die Welle selbst ab? | **nein**. Je genauer gerechnet wird, desto länger bleibt die Höhe gleich |
| Ist die Welle stabil? | **nein**. Kleine Abweichungen wachsen je Umlauf um etwa 18 % |
| Was passiert nach einer kleinen Störung? | In **allen** gerechneten Läufen verschwindet die Welle, und alles läuft ins Gleichgewicht |
| Kontrolle mit (Z) | **bestanden** |
| Widerspruch zum Bewiesenen (Gleichgewicht eindeutig und stabil) | **keiner** |

**Was das bedeutet.** Trifft die Rechnung zu, dann ist „**jede** Lösung mit Infektion läuft ins Gleichgewicht“ bei beliebigen Sterberaten falsch. **Nicht** widerlegt ist „**fast jede** Lösung läuft dorthin“. In der Wirklichkeit und in gewöhnlichen Simulationen sähe man diese Welle nicht auf Dauer.

## 2. Befunde

1. **Wichtig für die Darstellung: Die Welle ist instabil.** `SATZ.md`, Abschnitt 6, lässt offen, ob sie nahe Starts anzieht. Antwort nach meiner Rechnung: nein (Abschnitt 4). Der Satz in Abschnitt 1, „Kleine Störungen klingen ab, nur große Wellen nicht“, liest sich, als blieben große Wellen allgemein bestehen. Das stimmt nicht, in meinen Läufen klang jede gestörte Welle ab. Gemeint sein kann nur diese eine, genau getroffene Lösung. (Beide Stellen stehen auch in `c608660`. Dort nennt `versuche/gegenbeispiel-einfacher.md`, Punkt 8, die Simulation dazu „uneindeutig“. Die Floquet-Rechnung ist eindeutig.)
2. **Die Welle liegt nahe an einer Grenze.** Vergrößert man μI und μR von M gemeinsam, endet dieser Zweig schon beim Faktor 1,2457. „Mildere Raten“ sind also nur in engem Rahmen möglich, jedenfalls in dieser Richtung und für diese Welle.
3. **Bei denselben Raten gibt es eine zweite Welle** (Periode 1,016678). Sie ist ebenfalls instabil. Für den Satz ist das unerheblich.
4. **Vorschlag, kein Fehler:** Für die milderen Raten scheint ein eigener strenger Nachweis erreichbar, siehe Abschnitt 7.

Keinen Fehler in Raten, Startwerten oder Zahlen der Abschnitte 3 und 6 gefunden, soweit nachgerechnet.

## 3. Die Lösung, direkt bestimmt

**Verfahren 1** (`shoot.py`, `flow.cpp`): alle 800 Städte, 2.400 Größen und die Periode T als Unbekannte. Verlangt wird: Nach der Zeit T/400 steht der Ring genau so da wie vorher, nur um ein Paar verschoben. Taylor-Verfahren der Ordnung 30, Residuen mit etwa 33 Dezimalstellen, Newton-Verfahren.
**Verfahren 2** (`fourier.py`): ein einziges Paar, keine Zeitschritte. Bei gegebener Zahl der Neuansteckungen ist jede Stadt linear und in Fourierreihen exakt lösbar. Übrig bleiben zwei Gleichungen. Residuen mit etwa 19 Stellen. μI und μR gehen nur über L = γμR + δμI + μIμR ein, dort löscht sich nichts aus.

| | Periode | größtes Residuum |
|---|---|---|
| Verfahren 1 | 1,000000000004051038651248784 | 4·10⁻³³, mit feineren Schritten und Ordnung 34: 7·10⁻³³ |
| Verfahren 2, 1.024 Punkte | 1,000000000176736 | 4·10⁻¹⁸ |
| Verfahren 2, 2.048 Punkte | 1,000000000004051 | 7·10⁻¹⁸ |
| Verfahren 2, 4.096 Punkte | 1,000000000004051 | 10⁻¹⁷ |

- **Vergleich aller 2.400 Werte** (`compare.py`): größter Unterschied 1,1·10⁻⁴ bei 1.024, 1,4·10⁻⁹ bei 2.048 und 2,7·10⁻¹⁵ bei 4.096 Punkten. Die steile Front ist damit aufgelöst, die letzten Fourierglieder liegen bei 10⁻²⁰.
- **Unabhängig von den Startwerten des Pull Requests:** Aus einer einfachen Cosinus-Kurve als Anfang findet Verfahren 2 dieselbe Welle.
- Die gegebenen Startwerte weichen höchstens 1,3·10⁻⁹ (relativ zum Gleichgewicht) von der Lösung ab.
- **Positiv und weit weg vom Gleichgewicht:** y_M/y\* läuft zwischen 0,1024 und 1,5034. Die kleinste aller sechs Größen bleibt über 0,10 ihres Gleichgewichtswerts, y kommt also nicht in die Nähe von 0.
- Dass T nicht genau 1 ist, sondern 1 + 4·10⁻¹², liegt an den gerundeten Raten und schadet nicht.

Die Lösung mit 38 Stellen liegt in `results/wave_quad.txt` (Zeile j = Paar j, x, y, z für M und C, geteilt durch das auf 17 Stellen gerundete Gleichgewicht) und `wave_quad_tau.txt` (T/400).

## 4. Stabilität und lange Läufe

**Floquet-Multiplikatoren** (Faktor, um den eine kleine Abweichung je Umlauf wächst, `shoot.py`, `floquet.py`):

| Multiplikator | Betrag | |
|---|---|---|
| −0,41707 ± 1,10166 i | **1,17796** | instabil, wächst mit Rate 0,164 je Umlauf |
| 1 | 1,0000000000 | Verschiebung in der Zeit, muss 1 sein |
| alle übrigen | ≤ 0,91319 | klingen ab |

Mit dem zweiten Zeitverfahren nachgemessen: Die Welle ± 10⁻⁵ mal die instabile Richtung, einen Umlauf gerechnet, ergibt den vorhergesagten Wert auf 2,4·10⁻⁴ (Größe 0,42).

**Lange Läufe** (`sim.cpp`, `longrun.py`). Zwei Verfahren: RK4 (explizit, x, y, z) und SDIRK4 (implizit, in M mit x + y + z als Größe, damit sich μI und μR nicht auslöschen). „Verlässt die Welle“ heißt: Die Höhe weicht um mehr als 0,05 ab.

| Start | Verfahren, Schritte je Umlauf | verlässt die Welle bei t | Abstand vom Gleichgewicht am Ende |
|---|---|---|---|
| gegebene Startwerte | SDIRK4, 20.000 | 116 | 7·10⁻⁵ (t = 200) |
| gegebene Startwerte | SDIRK4, 40.000 | 129 | 1,1·10⁻² (t = 165) |
| gegebene Startwerte | RK4, 600.000 | 153 | 3·10⁻³ (t = 200) |
| Welle mit 0,01 % Zufallsstörung | SDIRK4, 20.000 | 43,5 | 4·10⁻⁴ (t = 110) |
| Welle mit 1 % Zufallsstörung | SDIRK4, 20.000 | 12 | 10⁻⁴ (t = 90) |

**Deutung.** Die Höhe sinkt nicht langsam. Bei RK4 stimmen Kleinst- und Größtwert bis t = 40 auf 10⁻⁹. Danach bricht die Welle ab, und zwar umso später, je kleiner der Fehler am Anfang und je Schritt ist. So sieht eine echte, aber instabile periodische Lösung aus. Das Abklingen kommt also vom Verstärken der Rechenfehler durch das Modell, nicht von einem Verlust in der Welle selbst.
Wäre die Welle nur eine langsam abklingende Lösung, könnte Verfahren 1 kein Residuum von 10⁻³³ erreichen.

## 5. Die Formeln mit ε (200 Paare)

- **Raten** (`eps_wave.py`): positiv, angegebenes Gleichgewicht und R0 > 1 stimmen auf mehr als 34 Stellen.
- **Welle im vollen Modell:** mit 1.024 und 2.048 Punkten gefunden für ε = 10⁻⁷, 10⁻⁶, 3·10⁻⁶, 5·10⁻⁶, 7·10⁻⁶, 10⁻⁵, 1,2·10⁻⁵ und 1,4·10⁻⁵. Perioden 0,99998959, 0,99946451, 0,99822407 und 0,99261960 für ε = 10⁻⁷, 10⁻⁶, 3·10⁻⁶ und 10⁻⁵, wie in `results/eps.txt` des Pull Requests. Bei 8,5·10⁻⁶ lief das Newton-Verfahren fehl, davor und danach nicht, das deute ich als schlechten Startwert. Das Residuum ist hier durch Rundung auf 10⁻⁷ (kleinstes ε) bis 10⁻¹² begrenzt.
- **Grenzmodell ε = 0** (`limit_ring.py`): Welle mit Periode 1,0000468 (im Pull Request 1,000047). **Auch sie ist instabil:** Multiplikatoren 4,494 und Betrag 1,257. Für kleine ε > 0 ist dasselbe zu erwarten, dort habe ich die Stabilität nicht gerechnet.

## 6. Kontrolle mit (Z) und Vergleich mit dem Bewiesenen

**Die Welle direkt verfolgt** (`control.py`, 1.024 Punkte, Raten und Gewichte sonst fest):
- *μI und μR von M gemeinsam vergrößert.* Bis (Z) gilt, wäre ein Faktor von etwa 1,15 Millionen nötig. Der Zweig kehrt schon bei **1,2457** um, läuft zurück und trifft die alten Raten als zweite Welle (Multiplikatoren 1,274 und Betrag 1,059, `floquet_wave2.txt`). Er erreicht (Z) nicht.
- *μS von M verkleinert.* Bis Faktor 5,2 gibt es die Welle weiter, sie wird höher und langsamer. Dort habe ich von Hand abgebrochen. Wo dieser Zweig endet, weiß ich nicht.

**Simuliert** (`zcontrol.py`, Start auf der alten Welle):

| Änderung an M | μS/(2q₁), (Z) heißt ≤ 1 | Verlauf |
|---|---|---|
| μI, μR mal 1,3 | 885.440 | jenseits der Umkehr, bei t = 40 noch nicht abgeklungen (Abstand 1,2). Länger nicht gerechnet |
| μI, μR mal 2 | 575.540 | Abstand 1,5·10⁻² bei t = 40 |
| μI, μR mal 1.000 | 1.151 | 10⁻⁴ nach 6 Umläufen |
| **μI, μR mal 1.200.000** | **0,960** | **nach einem Umlauf weg**, Rest 1,9·10⁻² klingt langsam und gleichmäßig ab |
| μS geteilt durch 1.000 | 1.151 | 10⁻² bei t = 60 |
| **μS geteilt durch 1.200.000** | **0,959** | **keine Welle**, der Abstand sinkt stetig, aber sehr langsam (0,65 bei t = 60) |

Weil die Welle instabil ist, beweist das Abklingen in einer Simulation allein nicht, dass es keine Welle gibt. Aussagekräftiger ist das Verfolgen des Zweigs. Ein Verstoß gegen den bewiesenen Satz ist nicht aufgetreten.

**Gleichgewicht** (`check_rates.py`, 40 bis 60 Stellen). Es ist linear stabil, größter Realteil −0,0767 je Umlauf. Ein Start mit bis zu 30 % Zufallsabweichung lief hinein (7·10⁻⁴ bei t = 90), stieg vorher aber bis auf das 2,4-fache an.
Eindeutig ist es auch direkt zu sehen: Im Gleichgewicht ist y jeder Stadt eine wachsende, streng konkave Funktion von y der Vorgängerin mit Wert 0 bei 0. Einmal um den Ring ergibt das wieder so eine Funktion, und die hat höchstens einen positiven Fixpunkt.
Eine instabile Welle neben einem stabilen Gleichgewicht widerspricht dem nicht.

**Raten im Einzelnen:** R0 = 29,726730043878653. Verhältnis linke durch rechte Seite, „erfüllt“ heißt ≤ 1, bei (B) < 1:

| | (K) | (Z) | (B) |
|---|---|---|---|
| M | 2,3·10⁶ | 1,15·10⁶ | 22,56 |
| C | 2,1·10⁻⁶ | 1,0·10⁻⁶ | 0,99844 |

## 7. Vorschlag: strenger Nachweis für die milderen Raten

Verfahren 1 hat ein Residuum von 10⁻³³, und die Inverse der Newton-Matrix hat die Norm 1,5·10⁷ (Zeilensummen). Das lässt sehr viel Luft für den üblichen Nachweis mit Fehlerschranken (Newton-Kantorowitsch oder Krawczyk). Zu rechnen wäre nur die Zeit T/400 für 2.400 Größen mit Intervallen.
Das gäbe ein zweites Gegenbeispiel mit festen, viel weniger extremen Raten, ohne Grenzmodell und ohne Fixpunktsatz von Schauder. **Das ist eine Einschätzung, kein Ergebnis:** Wie stark die Intervalle über die 250 Schritte wachsen, habe ich nicht untersucht. Nötig wäre danach noch ein zweites, unabhängig geschriebenes Programm.

## 8. Nicht geprüft

- Der Beweisentwurf, Abschnitte 4 und 5, in beiden Fassungen, `limit_proof.py`, `explicit_rates.py` und die Raten für ε = 10⁻²⁰.
- Keine Intervallrechnung. Alle Fehlerangaben sind Vergleiche von Rechnungen, keine Schranken.
- Stabilität der Wellen im vollen Modell für kleine ε, und das Ende des Zweigs bei kleinerem μS.
- Ob es bei diesen Raten weitere, vielleicht stabile Wellen oder andere Dauerbewegungen gibt. Gesucht habe ich nicht danach, die Läufe endeten alle im Gleichgewicht.
- Kleinere Ringe, andere Netze, Neuheit.
- `run_all.sh` ist nicht in einem Stück gelaufen, die Teile einzeln. Die drei Läufe ab den gegebenen Startwerten waren länger angesetzt, ich habe sie vorzeitig beendet und bis zur angegebenen Zeit ausgewertet. Prüfer und Verfasser sind dasselbe Modell.
- Ein erster Versuch von Verfahren 1 aus einem um 5 % gestörten Start kam in acht Schritten nicht ans Ziel und wurde abgebrochen. Ersetzt durch den Cosinus-Start in Verfahren 2.
