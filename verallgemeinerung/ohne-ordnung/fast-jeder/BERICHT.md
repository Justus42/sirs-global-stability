# Läuft fast jeder Verlauf ins Gleichgewicht? Numerisch: nein

Stand 23.12.2026, Claude Opus 5.6. **Status: numerischer Hinweis, kein Beweis.** Kein Mathematiker und keine andere Sitzung hat das gelesen. Modell und Bezeichnungen wie in `../gegenbeispiel/SATZ.md`, ohne Impfung (ν = 0).

## 1. Antwort

Gefragt war: Netz-SIRS mit beliebigen positiven Sterberaten und R0 > 1, ohne die Bedingungen (Z) und (B). Läuft dort wenigstens **fast jeder** Start mit Infektion ins Gleichgewicht?

**Nach der Rechnung nicht.** Gefunden ist ein Netz aus 600 Städten mit festen Raten aus höchstens zwei Ziffern, in dem eine **stabile Welle** umläuft. Kleine Abweichungen von ihr schrumpfen auf Dauer je Umlauf mindestens auf 52 %. Auch nach zufälligen Störungen von 10 % und 30 % in allen 1.800 Größen kam die Welle in der Simulation zurück.
Trifft das zu, dann bleibt eine offene Menge von Starts für immer in der Welle, und „fast jeder“ ist für diese Raten falsch. Weil die Welle anziehend ist, gilt das auch für alle Raten in einer kleinen Umgebung.

Das Gleichgewicht ist im selben Netz ebenfalls stabil. Wohin ein Ausbruch läuft, hängt dort also vom Start ab.

Die Raten sind medizinisch sinnlos (siehe Abschnitt 2). Über echte Krankheiten sagt das nichts.

**Was nicht berührt ist:** die Vermutung von Gatti und Como (dort keine Geburten und Todesfälle) und alle Sätze mit den Bedingungen (K), (Z), (B). Die Städte M verletzen alle drei.

**Zum Beispiel aus Satz G (400 Städte):** Im Grenzmodell (ε = 0) ist dessen Welle instabil. Der größte Faktor je Umlauf ist 4,49, dazu kommt ein komplexes Paar mit Betrag 1,257. Das stimmt mit Pull Request 138 überein. Für ε = 10⁻²⁰ selbst ist es nicht gerechnet.

## 2. Das Netz

Ein Ring aus 300 gleichen Paaren (M, C). Jede Stadt wird nur von ihrer Vorgängerin angesteckt. Die Raten sind genau diese Dezimalzahlen (`results/rates_n300.txt`):

| Stadt | μS | γ | μI | δ | μR | Gewicht W (von der Vorgängerin) |
|---|---|---|---|---|---|---|
| M | 14000 | 5400 | 0,001 | 18000 | 0,0033 | 1,5·10¹³ |
| C | 0,00039 | 27 | 1700 | 3,5 | 220 | 0,0022 |

- R0 = 59,4859. Ein Umlauf der Welle dauert 0,985954562 Zeiteinheiten.
- Gleichgewicht: In M x\* = 0,99991, y\* = 627, z\* = 188. In C x\* = 2,83·10⁻⁴, y\* = 2,26·10⁻⁷, z\* = 2,73·10⁻⁸.
- In der Welle schwankt y in C zwischen dem 0,0031- und dem 1,63-Fachen des Gleichgewichtswerts.
- C erfüllt (K), (Z) und (B). M verletzt alle drei. Für (Z) müsste μS/(2q₁) ≤ 1 sein, es ist 4,6·10⁶. In M sterben Empfängliche also millionenfach schneller als Infizierte und Immune.

## 3. Womit die Stabilität gerechnet ist

Eine Störung der Welle wächst oder schrumpft je Umlauf um Faktoren e^σ. Ein Faktor ist immer 1 (Verschiebung in der Zeit). Stabil heißt: Alle anderen haben Betrag unter 1.

| Verfahren | Ergebnis |
|---|---|
| **1. Kollokation** für ein einziges Paar (`floquet_modes.py`), Gitter mit 201, 301 und 401 Punkten | σ = −0,6961 ± 4,4678i, −1,0694 ± 10,214i, −1,1419 ± 16,243i, auf allen drei Gittern bis auf 10⁻⁵ gleich |
| dazu das Argumentprinzip | rechts von Re σ = −0,3 liegt für \|Im σ\| < 60 genau ein Exponent, der triviale |
| **2. Reine Zeitschritte** im ursprünglichen Modell mit allen 1.800 Richtungen (`monodromy.cpp`, `floquet_time.py`) | ein Faktor 1,000000, alle anderen höchstens 0,51884 |

- Das zweite Verfahren braucht keine Annahme über die Form der Störung. Der größte Faktor gehört zu schnellen Mustern mit Vorzeichenwechsel von Paar zu Paar (σ = −0,656, |Im σ| bis 942). Diesen Bereich hat das erste Verfahren nicht abgesucht.
- Kontrolle im zweiten Verfahren: Nach einem Schritt liegt der Ring bis auf 6,8·10⁻¹⁰ (relativ) um ein Paar gedreht auf sich selbst. Die Zeitrichtung geht bis auf 4,7·10⁻⁷ in sich über.
- Beide Verfahren sind von derselben Sitzung geschrieben. Das zweite bekommt Startwerte und Umlaufzeit vom ersten.

**Simulationen** des vollen Modells (`fullsim.cpp`, klassisches RK4, fester Schritt). H misst den mittleren Ausschlag in den Städten C: Das Gleichgewicht hat 0, die Welle 0,50005.

| Start | H am Anfang | Verlauf |
|---|---|---|
| Welle, alle x, y, z zufällig um 10 % gestört | 0,5019 | nach 9 Umläufen 0,50003, nach 16 Umläufen 0,50004: zurück auf der Welle |
| Welle, alle x, y, z zufällig um 30 % gestört | 0,5832 | nach 7 Umläufen 0,50054, das letzte Zittern klingt noch ab: zurück an der Welle |
| Gleichgewicht, zufällig um 10 % gestört | 0,0045 | nach 6 Umläufen 0,0000025: zurück ins Gleichgewicht |

Je Größe ist es ein Lauf mit einer Zufallszahl. Wie groß der Einzugsbereich der Welle ist, ist damit nicht vermessen. Ein Ausbruch mit wenigen Infizierten in einer gesunden Bevölkerung ist nicht gerechnet, weil das Verfahren dafür zu langsam ist.

## 4. Kontrolle mit (Z)

Gilt in jeder Stadt (Z), dann ist jede Welle ausgeschlossen (`../DOPPELT.md`). Die Rechnung muss das wiedergeben.

- **Schar verfolgt** (`control.py`): μI und μR von M gemeinsam mit einem Faktor f vergrößert, alles andere gleich. Die Schar der Wellen kehrt bei **f = 62,6** um und läuft als zweite, kleinere Welle zurück. Für (Z) in der einfachen Form wäre f = 7·10⁶ nötig. Die Welle erreicht (Z) also bei weitem nicht.
- **Simuliert** mit f = 100 (`results/rates_n300_f100.txt`), gestartet auf der alten Welle: Die Welle verschwindet. H fällt von 0,50 auf 0,03 nach 2 und auf 0,00006 nach 6 Umlaufzeiten, der Ring läuft ins Gleichgewicht.
- Nicht aussagekräftig war ein Lauf mit Raten, die (Z) erfüllen (μI = μR = 7000 in M): Dort bricht die Infektion zuerst auf etwa e⁻³⁷¹ des Gleichgewichtswerts ein, und die Erholung dauert Tausende Zeiteinheiten.

## 5. Suchweg und Suchbereich

1. **Grenzmodell** (zwei Zahlen m, c und die Ringlänge n; `scan_limit.py`, `limit_large_n.py`). Je n gibt es eine Schar von Wellen, von großem zu kleinem Ausschlag bis zu einer Umkehr.
   Bei großem Ausschlag wächst ein schwingendes Paar, kurz vor und nach der Umkehr eine reelle Störung. Bis 3.200 Paare überlappen sich beide Bereiche, die Schar ist überall instabil:

   | Paare | größter Betrag des schwingenden Faktors, sobald die reelle Störung zu wachsen beginnt |
   |---|---|
   | 400 | etwa 1,2 |
   | 800 | etwa 1,07 |
   | 1200 | etwa 1,04 |
   | 1600 | etwa 1,02 |
   | 3200 | etwa 1,01 |

   Bei 12.800 Paaren scheint sich dazwischen ein schmales stabiles Fenster zu öffnen (σ etwa −0,004 bis −0,008). Das liegt an der Grenze der Genauigkeit dieses Gitters: Der triviale Exponent kommt dort als −0,003 statt 0 heraus. **Nicht aufgelöst.**
2. **Volles Modell, alle zehn Raten frei** (`optimize.py`, schrittweise lineare Optimierung). Bei 400 Paaren blieb der größte Exponent bei +0,075 stehen. Ab etwa 536 Paaren wurde er negativ.
   Ein erstes stabiles Beispiel mit 600 Paaren (`results/rates_n600.txt`) hat σ = −0,0434, mit beiden Verfahren. Seine Welle verträgt aber fast nichts: Bei 0,01 % Störung blieb sie, bei 0,2 % und 1 % verschwand sie.
3. **Zweite, kräftige Sorte von Welle** mit großem Ausschlag, bei etwa 690 bis 765 Paaren gefunden. `shrink.py` verkürzt den Ring bei erhaltener Stabilität (`results/shrink.txt`):
   Bei 208 Paaren (416 Städte) ist σ = −0,293, bei etwa 201 Paaren noch −0,09. Dort blieb das Programm stecken. Ob es kürzer geht, ist offen. Das Beispiel aus Abschnitt 2 liegt absichtlich weiter weg vom Rand.

Nur Ringe aus zwei Stadttypen sind untersucht. Über andere Netze und über mildere Raten sagt die Suche nichts. Gescheiterte Wege stehen in `versuche/fast-jeder.md`.

## 6. Einschätzung zum Beweis

**„Fast jeder“ für alle Raten zu beweisen, ist nach dieser Rechnung aussichtslos**, weil die Aussage wohl falsch ist. Mit (Z) oder (B) in jeder Stadt ist schon „jeder“ gezeigt. Ob dazwischen ein Bereich liegt, in dem nur „fast jeder“ gilt, ist offen.

**Das Gegenbeispiel zu „fast jeder“ streng zu machen, halte ich für machbar, aber aufwendig.** Nach Abschnitt 4 des Protokolls braucht es zwei unabhängige Programme mit Fehlerschranken. Ein möglicher Weg:

1. **Die Welle gibt es.** Wie in `../gegenbeispiel/limit_proof.py`, aber gleich für das volle Paar mit den Raten aus Abschnitt 2. Zu gegebenem Ansteckungsdruck ist jede Stadt linear, die Bauform bleibt also dieselbe. Neu ist die große Rate F\* = 3,4·10⁶ in M.
   Der vorhandene Übergang vom Grenzmodell (`../grenzuebergang/`) hilft hier nicht direkt, denn diese Welle liegt nicht nahe am Grenzmodell: In C sind alle Raten mäßig.
2. **Sie ist anziehend.** Zu zeigen ist, dass außer dem trivialen alle 1.799 Faktoren Betrag unter 1 haben. Entweder über das Argumentprinzip für ein Paar im Streifen |Im σ| ≤ 300π mit Fehlerschranken oder über eine passende Norm, in der ein ganzer Umlauf quer zur Welle verkürzt. Der Faktor 0,52 lässt dafür viel Platz.
   Riskant sind die schnellen Muster (|Im σ| bis 942): Je Paar wird dort nur um etwa 0,2 % gedämpft, Fehlerschranken müssen also schärfer sein als das.
3. **Schluss.** Aus 1 und 2 folgt mit dem Standardsatz über anziehende periodische Lösungen (Andronow-Witt) die offene Menge.

Der riskanteste Schritt ist 2, er sollte zuerst versucht werden. In Lean käme dieser Standardsatz dazu. Ob Mathlib ihn hat, habe ich nicht nachgesehen.

## 7. Schwachstellen für die Prüfung

- Keine Fehlerschranken, nur doppelte Genauigkeit. Die Raten in M überstreichen 16 Größenordnungen.
- Unabhängig nachrechnen sollte man zuerst: aus den Raten in Abschnitt 2 und `results/start_n300.txt` mit einem fremden, steifen Löser starten, zufällig stören, 10 Umläufe rechnen.
- Bei zu wenigen Zeitschritten wird RK4 hier instabil und liefert „nan“, keine falsche Welle.
- Die Neuheit ist nicht gesucht.

## 8. Dateien

`run_all.sh` rechnet die Zahlen aus den abgelegten Raten und Wellen neu. Die einzelnen Schritte sind gelaufen, das Skript als Ganzes noch nicht.
Die Suche selbst (`optimize.py`, `shrink.py`, `export.py`) steckt nicht darin. Ihre Zwischenstände sind nur zum Teil abgelegt, denn zum Nachprüfen des Beispiels braucht man sie nicht.
