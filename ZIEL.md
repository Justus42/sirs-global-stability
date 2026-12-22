# Ziel und mathematischer Startstand

Stand 22.12.2026. Alles unter „Vorarbeit“ ist **ungeprüft** und wird in Stufe 0 unabhängig nachgerechnet.

## Modell

Für Städte i = 1, …, n mit Anteilen x (empfänglich), y (infiziert), z (immun) und x + y + z = 1:

```
y_i' = x_i · Σ_j W_ij y_j − γ_i y_i
z_i' = γ_i y_i − δ_i z_i
```

W ist nichtnegativ und irreduzibel, alle γ_i und δ_i sind positiv. R0 ist der Spektralradius von
diag(γ)^(-1) W.

## Vermutung

Quelle: Giulia Gatti, Giacomo Como, „On the dynamic behavior of the network SIRS epidemic model“,
arXiv 2604.21065. Ist R0 > 1, dann läuft jeder Start mit y ≠ 0 gegen das eine endemische Gleichgewicht
(x*, y*, z*).

Laut dieser Arbeit bekannt: lokale Stabilität allgemein; globale Stabilität für eine Population und für
W vom Rang eins mit gleicher Genesungsrate. Weitere Teilergebnisse unter Zusatzbedingungen: Lin und So
(1993), Muroya, Enatsu und Kuniya (2013), Yang, Draief und Yang (2017). Die genauen Voraussetzungen prüft
die Literaturwache am Original.

## Vorarbeit (Claude Opus 5.6, 21. und 22.12.2026)

**1. Klassische Bauform.** Mit Gewichten a, b, c > 0:

```
V = Σ_i [ a_i/2 (x_i−x_i*)² + b_i/2 (z_i−z_i*)² + c_i (y_i − y_i* − y_i* ln(y_i/y_i*)) ]
```

**2. Explizite Gewichte.** Sei β_ij = c_i x_i* W_ij y_j*, mit c so gewählt, dass Zeilen- und Spaltensummen
von β gleich sind. Setze a_i = c_i/x_i* und b_i = c_i δ_i/(x_i* γ_i). Mit s_i = x_i/x_i* und v_i = y_i/y_i*:

```
V' = Σ_ij β_ij [ s_i (1 − v_j/v_i) − (s_i − 1)² v_j ] − Σ_i b_i (γ_i + δ_i)(z_i − z_i*)²
```

Von Hand hergeleitet und an 2.000 Zufallsfällen (n = 1 bis 5) auf etwa 10^(-15) bestätigt.

**3. Grenze dieser Gewichte.** Bei zwei Städten mit y_1*/x_1* ≠ y_2*/x_2* wird V' positiv nahe y = 0 bei
z = z*, wenn v_2/v_1 = sqrt(s_2/s_1) mit s_i = 1 + y_i*/x_i*. In 500 von 500 Zufallsfällen bestätigt. Bei
200 Paaren identischer Städte trat in Stichproben kein positiver Wert auf.

**4. Freie Gewichte.** Sucht man a, b, c per linearer Optimierung, fanden sich bei zwei Städten in 1.951 von
1.983 Zufallsfällen passende Gewichte. In 32 Fällen scheint die Bauform zu versagen. Drei und vier Städte:
431 von 434. Numerik mit gezielter Suche nach schlechtesten Zuständen, kein Beweis.

Beispiel, bei dem die Bauform scheinbar versagt (gerundet):

```
W = [[11.308, 10.113], [33.151, 3.262]],  γ = (2.965, 1.509),  δ = (0.094, 0.176)
```

**5. Kein Gegenbeispiel.** 5.201 simulierte Netze mit 2 bis 6 Städten liefen alle ins Gleichgewicht.

## Erste Ideen

- Aus der Formel in 2 eine Bedingung B ableiten, etwa über die Spreizung der y_i*/x_i*.
- Regel für a, b, c suchen, die den kritischen Zustand aus 3 abdeckt.
- V nahe y = 0 anders bauen, zum Beispiel mit gekoppelten Termen ln(y_1/y_2).
- Li-Muldowney-Methode (zweite Verbundmatrix), Kontraktion, Kleine-Verstärkung aus der Regelungstechnik.
- Gegenbeispielsuche dort, wo die Bauform versagt: stark ungleiche Raten, langsamer Immunitätsverlust.

## Risiken

- Die Folgerung von „V sinkt“ auf Konvergenz braucht Theorie, die in Mathlib vielleicht fehlt.
- Die Frage ist seit April öffentlich. Jemand anderes kann schneller sein.
- Die Zufallsquoten hängen von der Auswahl der Raten ab.
