# Nachrechnung der Vorarbeit (Stufe 0, Runde 1)

Stand 22.12.2026, Claude Opus 5.6. Kein Mathematiker hat das geprüft. Status aller Aussagen: **behauptet**.
Der Code ist neu geschrieben; der Code der Vorarbeit lag nicht vor. Zweite Fassung nach der Prüfung in
`pruefungen/pr-004.md` (Pull Request 6), siehe „Änderungen nach der Prüfung“.

| Punkt aus `ZIEL.md` | Ergebnis |
|---|---|
| 2 Formel für V' | bestätigt, exakt und für jede Städtezahl |
| 3 kritischer Zustand | bestätigt, mit Formel für das Vorzeichen |
| 3 identische Städte | **abweichend**: V' kann auch dort positiv werden |
| 4 freie Gewichte | Versagen ist echt, für Gewichte a, b, c ≥ 0 exakt nachgewiesen. Die Quote von 1,6 % ist **nicht übertragbar**: bei zwei Städten je nach Raten mindestens 0,1 % bis 38 %, bei drei und vier Städten mindestens 0 % bis 57 % |
| 5 Simulationen | bestätigt, kein Gegenbeispiel (Hinweis, kein Beleg) |

## Punkt 2

Mit s_i = x_i/x_i*, v_i = y_i/y_i*, β_ij = c_i x_i* W_ij y_j*, a_i = c_i/x_i*, b_i = c_i δ_i/(x_i* γ_i):

```
V' = Σ_ij β_ij [ s_i (1 − v_j/v_i) − (s_i − 1)² v_j ] − Σ_i b_i (γ_i + δ_i)(z_i − z_i*)²
```

- Je Stadt ist die Behauptung eine Gleichung zwischen Ausdrücken, in die die Nachbarn nur über
  L_i = Σ_j β_ij v_j eingehen. Diese Gleichung ist symbolisch geprüft. Es bleibt der Rest
  Σ_i (L_i − B_i v_i) mit B_i = Zeilensumme. Er verschwindet, weil Zeilen- und Spaltensummen gleich sind.
  Damit gilt die Formel für jedes n. Zusätzlich voll ausmultipliziert für n = 1, 2, 3 und exakt mit Brüchen
  in 300 von 300 Fällen (n = 1 bis 6). Eine absichtlich falsche Formel fiel in 300 von 300 Fällen auf.
- **c existiert immer.** Mit M_ij = x_i* W_ij y_j* lautet die Bedingung c_j Σ_k M_jk = Σ_i c_i M_ij. Teilt man
  die Zeilen von M durch ihre Summen, entsteht eine stochastische Matrix P, und u_i = c_i Σ_k M_ik muss
  u P = u erfüllen. M ist irreduzibel, weil W es ist und x*, y* > 0 sind. Nach Perron-Frobenius gibt es genau
  ein u > 0 bis auf einen Faktor. Ohne Irreduzibilität geht es schief: M = [[1,0],[1,1]] erlaubt nur
  c = (1, 0).

## Punkt 3

Sei y_i = ρ u_i y_i*, t = u_2/u_1 und s_i = (1 − z_i)/x_i*. Für ρ → 0 gilt bei zwei Städten

```
V' → β_12 (s_1 + s_2 − s_1 t − s_2/t) − Σ_i b_i (γ_i + δ_i)(z_i − z_i*)²
```

Die Klammer ist am größten bei t = sqrt(s_2/s_1) und hat dort den Wert (sqrt(s_1) − sqrt(s_2))².

- **Verschiedene Städte:** Bei z = z* ist s_i = 1 + y_i*/x_i*. Der Grenzwert ist also genau dann positiv,
  wenn y_1*/x_1* ≠ y_2*/x_2*. Exakt mit Brüchen bestätigt: 500 von 500.
- **Identische Städte bei z = z*:** Der gemischte Term ist −β_12 (1 + k)(v_1 − v_2)²/(v_1 v_2) mit k = y*/x*,
  also nie positiv. Dort stimmt die Vorarbeit.
- **Identische Städte bei z_1 ≠ z_2:** V' kann positiv sein. Hinreichend ist (Entwicklung um z*):

```
W_12 · γ · x*(1 − x*)/(x* + y*) > 2 (γ + δ)²
```

  Für δ → 0 wird daraus W_12 (1 − x*) > 2γ. Exaktes Beispiel: W = [[5,5],[5,5]], γ = 1, δ = 1/100,
  y = (10⁻⁶, 1,85·10⁻⁷), z = (0,71, 0,99) ergibt V' ≈ +0,0043.
- Treffer der Suche bei je 200 identischen Paaren: 13 (moderate), 76 (wide), 134 (slow), 103 (extreme). Das
  sind Untergrenzen. Warum die Vorarbeit keine fand, ist offen; ihr Code lag nicht vor.

**Folge für Bedingung B:** Eine Schranke nur an die Spreizung der y_i*/x_i* reicht für die expliziten
Gewichte nicht. Sie versagen auch bei Spreizung null.

## Punkt 4

**Verfahren.** V' ist linear in den Gewichten. Ein lineares Programm sucht Gewichte, ein Gegenspieler sucht
dazu Zustände mit V' > 0: direkt am Gleichgewicht, mit allen Städten nahe y = 0 (bis 10⁻¹²) und mit nur
einem Teil der Städte nahe y = 0. Jede Zeile ist auf Länge
eins normiert, damit kleine Werte nicht in einer Toleranz verschwinden.

**Versagen ist echt.** Scheitert die Suche, liefert sie wenige Zustände und Faktoren λ_k ≥ 0, sodass
Σ_k λ_k V'(Zustand k) für jedes einzelne Gewicht positiv ist. Dann ist V' für jede Wahl von Gewichten a, b, c ≥ 0 (nicht alle null) an
mindestens einem dieser Zustände positiv. `certificates.py` prüft das mit exakten Brüchen und einem streng
eingeschlossenen Gleichgewicht. Als „keine Gewichte“ zählt nur, was
diese Prüfung besteht: **2.139 Fälle**.

**Nicht untersucht** sind Gewichte mit negativem Vorzeichen. V kann auch mit leicht negativem a oder b ein
Minimum im Gleichgewicht haben. Nur für die beiden Beispiele unten hat der Prüfer auch das ausgeschlossen
(`pr-004.md`, Fehler 4); für die übrigen Fälle ist es offen.

- **Beispiel aus `ZIEL.md`:** Mit genau den gerundeten Werten gibt es keine Gewichte ≥ 0 (4 Zustände,
  `results/p4_example_certificate.json`). `p4_crosscheck.py` bestätigt die Summen getrennt davon mit 40 Stellen.
- **Auch identische Städte vom Rang eins scheitern:** W = [[5,5],[5,5]], γ = 1, δ = 0,01
  (`results/p4_identical_certificate.json`). Laut `ZIEL.md` ist globale Stabilität in dieser Klasse bekannt.
  Das Versagen sagt also etwas über die Bauform, nicht über die Vermutung.

**Quoten.** Raten log-gleichverteilt, W voll besetzt, nur Fälle mit R0 > 1. Alle Zahlen
sind **Untergrenzen**, weil die Suche ein Versagen übersehen kann:

| Verteilung | W | γ | δ | n = 2: keine Gewichte | n = 3 | n = 4 |
|---|---|---|---|---|---|---|
| moderate | 0,1–10 | 0,1–10 | 0,1–10 | 2 von 2.000 | 1 von 300 | 0 von 300 |
| wide | 0,01–100 | 0,1–10 | 0,001–10 | 315 von 2.000 | 54 von 300 | 48 von 300 |
| slow | 0,1–100 | 0,3–3 | 0,001–0,1 | 762 von 2.000 | 161 von 300 | 171 von 300 |
| extreme | 0,001–1000 | 0,01–100 | 0,0001–0,1 | 427 von 2.000 | 98 von 300 | 100 von 300 |

Unentschieden blieben 26 Fälle bei n = 2, 6 bei n = 3 und 10 bei n = 4, fast alle in „extreme“. In den übrigen
Fällen fand die Suche Gewichte, die sie nicht widerlegen konnte. Das ist **kein Nachweis**, dass es dort
Gewichte gibt. Das getrennt geschriebene Suchprogramm des Prüfers widerspricht auf den neuen Ergebnissen in
keinem dieser Fälle: 0 von 1.751 bei n = 3 und 4, 0 von 6.468 bei n = 2.

**Wo es scheitert** (n = 2, nach dem größeren δ/γ, `results/p4_where.txt`): 3 % bei δ/γ ≥ 1, aber 27 % bis
41 % bei δ/γ < 0,1. In den meisten Fällen (n = 2: 1.408 von 1.506) hat mindestens ein Beweiszustand alle
Städte nahe y = 0.

## Punkt 5

Integriert wird log y, damit sehr kleine y nicht auf null fallen. Je 1.500 Netze pro Verteilung, n = 2 bis 6,
je ein Drittel voll, gerichteter Ring und dünn besetzt, je drei Starts (Ausbruch in einer Stadt, zufällig, fast
alle immun).

- 18.000 von 18.000 Läufen endeten im Gleichgewicht (Abweichung unter 10⁻⁴, linear stabil).
- Auch alle 2.139 Netze ohne passende Gewichte aus Punkt 4 liefen ein, je drei Starts (6.417 Läufe).
- Schwächste Dämpfung: Realteil/Imaginärteil 0,008 (extreme), bei den Fällen aus Punkt 4 0,006. Kein instabiles Gleichgewicht.
- In „extreme“ fällt y rechnerisch bis 10⁻⁸⁷⁵⁰. Das ist nur Mathematik, keine Epidemie.

## Kontrollen

`run_all.sh` startet die Kontrollen vor der Suche und bricht ab, wenn eine scheitert.

| Kontrolle | Ergebnis |
|---|---|
| Eine Stadt: Gewichte müssen gefunden werden | 200 von 200 |
| Zeitumgekehrter Fluss: Suche muss scheitern | 200 von 200 |
| Exakte Prüfung lehnt Nachweis bei falschen Raten ab | ja |
| Drei Fälle des Prüfers: falsche Gewichte müssen widerlegt werden (20 Zufallsstarts) | 60 von 60 |
| Drei Fälle des Prüfers: Unlösbarkeit exakt nachgewiesen (5 Zufallsstarts) | 15 von 15 |
| Zweites Suchverfahren (Differential Evolution) gegen gefundene Gewichte, n = 2 und n = 3 | 0 von 77 widerlegt |
| Simulation, eine Stadt | 120 von 120 laufen ein |
| Simulation, 20 Immunstufen, instabiles Gleichgewicht | als „läuft nicht ein“ erkannt |

**Grenze der Suche:** Bei verschiedenen Städten sind die expliziten Gewichte aus Punkt 2 nachweislich immer
verletzt. Der Gegenspieler fand das in „extreme“ nur bei 190 von 200 Paaren, sonst bei 200 von 200. In den 10
übrigen ist V' am kritischen Zustand nach der Normierung kleiner als 10⁻⁸. Das ist nur eine Stichprobe und keine
Garantie, dass größere Verletzungen immer gefunden werden.

**Unterwegs korrigiert:** Die Schwelle 10⁻⁶ für „eingelaufen“ war zu streng. Zwei Läufe mit einer Stadt blieben
durch Rechenfehler bei 10⁻⁵ hängen. Jetzt gilt 10⁻⁴ bei genauerer Integration.

## Änderungen nach der Prüfung

- **Übersehene Verletzungen:** Der Gegenspieler suchte y → 0 vor allem für alle Städte gemeinsam. Neu ist eine
  Gruppe von Zuständen, in denen nur ein Teil der Städte nahe y = 0 liegt, auch mit fast allen immun. Außerdem
  startet er zusätzlich bei den Zuständen, die im linearen Programm gerade bindend sind.
- **Falsch eingeordnet waren 22 Fälle**, nicht nur die 3 vom Prüfer genannten: 2 bei n = 2 (beide „extreme“), 4 bei
  n = 3, 16 bei n = 4. Sie galten als „Gewichte gefunden“ und haben nachweislich keine. Alle Suchläufe zu Punkt 3
  und 4 sind neu gerechnet, ebenso die Simulation der Versagensfälle. Die 18.000 Läufe mit Zufallsnetzen hängen
  nicht von der Suche ab und sind unverändert.
- **Nachweise:** Nur die beiden Beispiele liegen im Repo. Die übrigen entstehen beim erneuten Lauf; der Prüfer hat
  das für die erste Fassung bestätigt.

## Wiederholen

`pip install -r requirements.txt`, dann `./run_all.sh` (rund 20 Minuten auf 4 Kernen), mit
`--with-random-simulations` zusätzlich die 18.000 Läufe (rund 12 Minuten). Alle Zufallsstarts sind fest.
