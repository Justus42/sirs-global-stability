# Dauerwelle mit drei Altersgruppen: Beweise

26.12.2026 (Berlin), Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis, gestützt auf Programme mit Fehlerschranken, kein Lean, von keinem Mathematiker gelesen. Beide Programme stammen von derselben Sitzung. Gegenlese durch eine andere: `pruefungen/pr-302.md`. Kurzfassung: `BERICHT.md`.

## 1. Modell und Beispiele

Tudors Modell mit drei Altersgruppen und lebenslanger Immunität, Beispiele 1 und 2 aus `pruefungen/tudor-1985.md` (Abschnitte 2 und 3), Parameter unverändert. Zeiteinheit: in Beispiel 1 die mittlere Lebensdauer, in Beispiel 2 ungefähr. S_i, I_i sind Anteile in Gruppe i, B = {S_i, I_i ≥ 0, S_i + I_i ≤ 1}. E = (S*, I*) ist das dort exakt angegebene Gleichgewicht mit Infektion.

Beispiel 1, mit J = λI_3, λ = 1454419637/320301, S_0 = 1, I_0 = 0:

```
S_i' = 3 S_{i-1} − (3 + J) S_i        I_i' = J S_i + 3 I_{i-1} − 103 I_i        i = 1, 2, 3,   in E ist J = 8
```

In Beispiel 2 sind alle Raten und Kontakte positiv, außer denen, die das Modell auf null setzt.

Σ = {I_3 = I_3*, I_3' > 0} heißt Schnitt, P(z) ein späterer Punkt desselben Verlaufs auf Σ, hier nach einer Zeit von rund 0,24. In Abschnitt 4 legt das Programm P stückweise fest. Wo zwei Stücke aneinanderstoßen, dürfte P in (a) bis (d) auch zwei verschiedene Rückkehrpunkte meinen, das schadet dort nicht. Für (e) wird gezeigt, dass P nahe Γ eine einzige stetige Abbildung ist.

## 2. Ergebnisse

**Satz 1 (es gibt eine Welle), Beispiele 1 und 2.** Es gibt einen nicht konstanten periodischen Verlauf Γ mit Infektion. Er geht durch I_3 = I_3* und

| | Beispiel 1 | Beispiel 2 |
|---|---|---|
| S_1/S_1*, S_2/S_2*, S_3/S_3* | 1,406781, 1,561835, 1,521158 | 1,379393, 1,520848, 1,483398 |
| I_1/I_1*, I_2/I_2* | 0,979327, 1,033764 | 0,982474, 1,032039 |
| Periode T | 0,242160742… | 0,240110432… |
| I_3 bleibt in | [0,0258 %, 0,6004 %] | [0,0303 %, 0,5667 %] |
| I_3 kommt unter und über | 0,0259 % und 0,6000 % | 0,0304 % und 0,5663 % |
| I_3 im Gleichgewicht | 0,1762 % | 0,1774 % |

Die Fehler sind kleiner als 10⁻²⁷ (Punkt relativ zu E, und Periode), die Ausgabe zeigt mehr Stellen. Dass T die kleinste Periode ist, wird nicht behauptet.

**Satz 2 (sie ist stabil), Beispiele 1 und 2.** Γ ist asymptotisch stabil, mit Phase: Jeder Start nahe genug bei Γ läuft exponentiell schnell auf einen zeitverschobenen Umlauf von Γ. Alle Multiplikatoren von P haben Betrag ≤ 0,94598 (Beispiel 1) und ≤ 0,95322 (Beispiel 2).

**Satz 3 (ein angegebener Startbereich), Beispiele 1 und 2.** N_0 ⊂ Σ sei die Röhre aus Abschnitt 4. **Jeder** Start in N_0 läuft auf dieselbe Welle Γ, ohne Ausnahme. Das gilt auch für jeden Start, dessen Verlauf N_0 trifft. Diese Menge enthält eine offene Umgebung jedes inneren Punktes von N_0 und den sechsdimensionalen Quader Q:

| Q | S_1/S_1* | S_2/S_2* | S_3/S_3* | I_1/I_1* | I_2/I_2* | I_3/I_3* |
|---|---|---|---|---|---|---|
| Beispiel 1 | 1,387–1,426 | 1,542–1,581 | 1,502–1,541 | 0,960–0,999 | 1,014–1,054 | 0,981–1,020 |
| Beispiel 2 | 1,360–1,399 | 1,501–1,540 | 1,464–1,503 | 0,964–1,002 | 1,012–1,052 | 0,981–1,020 |

Kein solcher Verlauf kommt zur Ruhe, und die Infektion stirbt nicht aus.

**Satz 4 (fast jeder Start), nur Beispiel 1.** Es gibt eine Menge M ⊂ B vom Volumen null und eine Zahl c > 0, sodass für jeden Start in B mit Infektion (I ≠ 0) außerhalb von M gilt: lim inf I_3 > 0 und lim sup I_3 − lim inf I_3 ≥ c. Die Infektion stirbt also nicht aus und schwankt für immer. c wird nicht beziffert, und ob alle diese Verläufe auf **dieselbe** Welle laufen, bleibt offen.

**Satz 5 (kleine Änderungen).** Zu jedem der beiden Beispiele gibt es ein ε_0 > 0, sodass auch bei jeder Änderung der Parameter um höchstens ε_0 eine stabile Dauerwelle nahe Γ existiert. Dazu gehört ein sehr langsamer Verlust der Immunität, 0 ≤ ε_i ≤ ε_0. ε_0 ist nicht beziffert.

## 3. Sätze 1 und 2: `code/orbit.py`

Rechnung in Kugelarithmetik (Arb, 320 Bit). Zustände y sind durch E geteilt.

- **Ein Zeitschritt.** Taylorreihe der Ordnung 44, 400 Schritte je Umlauf. Der Rest ist der nächste Taylorkoeffizient, ausgewertet auf einer Menge, die die Lösung im ganzen Schritt enthält (Picard: Liegt x + [0,h]·f(B') im Innern von B', dann bleibt die Lösung in B'). Für die Ableitung Dφ wird genauso verfahren, die Einschließung dort kommt aus Gronwall.
- **Krawczyk.** Unbekannt sind z = (y_1, …, y_5, T) bei y_6 = 1, gesucht ist eine Nullstelle von G(z) = φ_T(y) − y. Z ist der Würfel mit Radius 10⁻³³ um eine Näherung z_0, Y eine genäherte Inverse von DG. Das Programm bestätigt z_0 − Y G(z_0) + (Id − Y DG(Z))(Z − z_0) ⊂ int Z. Also hat G in Z genau eine Nullstelle. I_3' > 0 dort zeigt, dass der Verlauf nicht konstant ist. Das ist Satz 1.
- **Stabilität.** DP = (Id − f e_6ᵀ/f_6) Dφ_T auf den ersten fünf Koordinaten. Das Programm bestätigt ‖DP²⁵⁶‖ ≤ 6,7·10⁻⁷ (Beispiel 1) und ≤ 4,8·10⁻⁶ (Beispiel 2). Also ist der Spektralradius höchstens die 256. Wurzel. Satz 2 folgt aus dem Standardsatz über periodische Lösungen, deren Rückkehrabbildung Spektralradius < 1 hat. ∎

## 4. Satz 3: `code/region.cpp`

Ein zweites Programm, eigene Intervallarithmetik (double, nach außen gerundet), andere Koordinaten, anderes Verfahren.

**Koordinaten.** z = (S_i/S_i*, ln(I_i/I_i*)), z_E = (1,1,1,0,0,0). Auf Σ ist u = l·(z − z_E), mit u = 0 im Gleichgewicht und u ≈ 1 auf Γ. c_1, c_2, c_4, c_5 sind Polynome vom Grad 7 in u, w_i = z_i − c_i(u). l und c stehen exakt in `tube1.json` und `tube2.json`. Sie sind in Gleitkomma gewählt, das schadet nicht: Sie legen nur fest, welche Menge geprüft wird.

**Röhre.** N(U; r) = {z ∈ Σ: u ∈ U, |w_i| ≤ r_i}. **N_0 = N([0,25, 2]; 0,02, 0,02, 0,04, 0,04)**: S_1, S_2 je ± 2 % (vom Gleichgewichtswert) und I_1, I_2 je ± 4 % um eine Kurve, die von nahe E bis weit über Γ hinaus reicht. S_3 ist durch u festgelegt.

**Mengen verfolgen.** Ein Stück der Menge ist das Bild von [−1,1]^5 (bei Q: ^6) unter einem Polynom vom Grad 4 bis 6 plus Fehlermenge B·R. Alle weggelassenen Terme und Rundungen wandern in die Fehlermenge, die mit einer Einschließung von Dφ weitergereicht wird (Taylormodelle mit Lohner-Verfahren). Jeder Punkt läuft für seine eigene, genäherte Rückkehrzeit. Den Rest bis Σ erledigt dz/dz_6 = f/f_6, dafür wird f_6 > 0 auf dem ganzen Weg nachgewiesen.

**Vom Programm bestätigt**, für jedes Beispiel (`results/tube*.txt`, `chain*.txt`, `box*.txt`):

| | Aussage | Beispiel 1 | Beispiel 2 |
|---|---|---|---|
| (a) | P ist auf N_0 definiert, P(N_0) ⊂ N_0, \|w'\| ≤ 0,003 | \|w'\| ≤ 0,00122 | ≤ 0,00127 |
| (b) | Auf N_0 mit u ≤ 0,97 ist u' > u und u' < 1,03. Mit u ≥ 1,03 ist u' < u und u' > 0,97. Dazwischen bleibt u' dazwischen | Schritt ≥ 0,00127 | ≥ 0,00077 |
| (c) | Mit N_k = N([0,96, 1,04]; r_k), r_1 = 0,003, r_2 = 3·10⁻⁴, r_3 = 3·10⁻⁵, r_4 = 10⁻⁵ (alle vier gleich): P(N_0 mit u ∈ [0,96, 1,04]) ⊂ N_1, P(N_1) ⊂ N_2, P(N_2) ⊂ N_3, P(N_3) ⊂ N_4, P(N_4) ⊂ N_4 | ja | ja |
| (d) | Wie (b) auf N_4 mit 0,001 statt 0,03 | Schritt ≥ 4,4·10⁻⁵ | ≥ 3,7·10⁻⁵ |
| (e) | Auf der konvexen Hülle K von N* = N_4 ∩ {\|u−1\| ≤ 0,001} ist ‖DP‖ ≤ κ in der Norm max(\|δu\|, \|δv_i\|/0,3), mit v_i = z_i − c_i(1) − c_i'(1)(u − 1) | κ = 0,98175 | 0,98871 |
| (e') | Für **jeden** Start in K steigt I_3 im ganzen Zeitfenster F streng und geht dort genau einmal durch I_3*. Alle in (e) und in (d) bei \|u−1\| ≤ 0,001 benutzten Rückkehrzeiten liegen in F, und die Periode T aus `orbit.py` auch | F = [0,24209, 0,24222], Zeiten in [0,24212, 0,24219] | F = [0,24003, 0,24018], Zeiten in [0,24008, 0,24013] |
| (f) | Jeder Start in Q trifft N_0 | 64 Teile | 64 Teile |

Bei (e) wird DP auf einer etwas größeren geraden Röhre eingeschlossen, die K enthält (die Krümmung von c ist mitgerechnet). Die Norm misst v_i, den Abstand zur **Tangente** der Kurve bei u = 1, nicht das gekrümmte w_i. Nur so ist sie eine Norm auf einem linearen Raum, und nur so passt sie zur Strecke zwischen zwei Punkten.

**Zu (e'), warum das nötig ist.** Die 400 Stücke in (e) werden einzeln gerechnet, jedes mit seiner eigenen genäherten Rückkehrzeit. Für Banach braucht man aber eine einzige stetige Abbildung. Das Programm zeigt deshalb für jedes Stück k, dass I_3 auf t_k ± 10⁻⁴ streng steigt, und bildet den Durchschnitt F aller dieser Fenster. Weil alle Rückkehrzeiten in F liegen, gehören sie zu demselben, in F einzigen Durchgang. P(x) := Verlauf von x bei seinem Durchgang in F ist damit auf ganz K eindeutig und nach dem Satz über implizite Funktionen glatt, und (d) sagt P(N*) ⊂ N*. (Diese Lücke hat die Gegenlese gefunden.)

**Beweis von Satz 3.** Sei z ∈ N_0. Nach (a) bleiben alle P^n(z) in N_0. Solange u < 0,97, wächst u je Umlauf um mindestens den Schritt in (b). u erreicht also nach endlich vielen Umläufen [0,97, 1,03], ohne darüber zu springen, und bleibt dort. Von oben genauso. Nach (c) liegen die Punkte vier Umläufe später in N_4 und bleiben dort. Nach (d) kommen sie in N* = N_4 ∩ {|u−1| ≤ 0,001} und bleiben dort. Dort ist P nach (e') eine einzige glatte Abbildung. Für x, y ∈ N* liegt die Strecke in K, also ist nach (e) |P(x) − P(y)| ≤ κ|x − y|. N* ist abgeschlossen und P(N*) ⊂ N*. Nach Banach hat P in N* genau einen Fixpunkt, und alle Folgen laufen exponentiell schnell hinein.
Der Fixpunkt ist Γ: `orbit.py` bestätigt, dass der Punkt aus Satz 1 in N* liegt (|u−1| < 0,0009, |w| < 9·10⁻⁶), und seine Periode T liegt in F. Also ist er ein Fixpunkt von P. Nähe auf Σ überträgt sich durch stetige Abhängigkeit auf den ganzen Umlauf. Für Q gilt (f). ∎

Damit ist die Existenz von Γ ein zweites Mal bewiesen, ohne Krawczyk und mit anderer Arithmetik.

## 5. Satz 4: fast jeder Start in Beispiel 1

**Vorweg.** B ist kompakt und wird nicht verlassen. Ist I ≠ 0 am Anfang, dann sind für t > 0 alle S_i, I_i > 0 (1 steckt über das Altern 2 und 3 an, 3 steckt alle an). E ist das einzige Gleichgewicht mit Infektion (`pruefungen/tudor-1985.md`, Abschnitt 3: 1 = (λ/103)(q³ + (3/103)q² + (3/103)²q) mit q = 3/(3+J), die rechte Seite wächst mit q).

**Schritt 1: Die Infektion stirbt nicht aus, mit einer Schranke für alle Starts.** Angenommen, lim sup J ≤ ε. Dann ist schließlich J ≤ 2ε, und nacheinander für i = 1, 2, 3 schließlich S_i ≥ σ_i = (3/(3+3ε))^i. Also gilt schließlich I' ≥ A_ε I komponentenweise, wobei A_ε aus der Matrix A am infektionsfreien Zustand entsteht, wenn man dort S_i = 1 durch σ_i ersetzt. A_ε ist außerhalb der Diagonale nicht negativ und irreduzibel, und S(A_ε) → S(A) ≥ 4440. Für ein festes kleines ε ist S(A_ε) > 0, mit positivem Linkseigenvektor v. Dann wächst v·I exponentiell, Widerspruch zu I ≤ 1. Also ist lim sup J > ε für jeden Start mit I ≠ 0, mit demselben ε.

Daraus folgt: Es gibt ε' > 0 mit lim inf J ≥ ε' für alle diese Starts. Sonst gäbe es zu jedem n (mit 1/n < ε) einen Start x_n mit I ≠ 0 und lim inf J < 1/n. Weil J immer wieder über ε steigt, gibt es Zeiten s_n < t_n mit J(s_n) = ε, J(t_n) = 1/n und J ≤ ε dazwischen. Die Zustände y_n zur Zeit s_n liegen in B, eine Teilfolge konvergiert gegen ein y ∈ B mit J(y) = ε, also I ≠ 0.
- Bleibt t_n − s_n auf einer Teilfolge beschränkt, dann konvergiert es dort (weitere Teilfolge) gegen ein t*, und der Verlauf von y hat J(t*) = 0. Das geht weder bei t* = 0 (dort J = ε) noch bei t* > 0 (dort J > 0, siehe Vorweg).
- Geht t_n − s_n gegen unendlich, dann hat der Verlauf von y für alle t ≥ 0 J ≤ ε, also lim sup J ≤ ε. Das ist eben ausgeschlossen worden.

(Das ist ein bekannter Schluss, „gleichmäßig schwache Persistenz gibt gleichmäßige Persistenz“, meines Wissens Thieme 1993. Das Zitat ist ungeprüft, der Beweis braucht es nicht.)

**Schritt 2: die Ausnahmemenge.** E hat vier Eigenwerte mit negativem und zwei mit positivem Realteil, keinen mit Realteil null (`pruefungen/code/tudor-1985/rigorous.py`). Seine lokale stabile Mannigfaltigkeit W ist vierdimensional, und ein Verlauf, der in einer kleinen Umgebung V von E bleibt, liegt in W und läuft nach E. M sei die Menge der Starts, die nach E laufen, also M = ∪_n φ_n⁻¹(W). φ_n ist ein Diffeomorphismus auf sein Bild, also hat M Volumen null.

**Schritt 3: Wer nicht nach E läuft, bei dem hat I_3 keinen Grenzwert.** Hätte I_3 den Grenzwert a, dann wäre a > 0 nach Schritt 1. Die Gleichungen für S_1, S_2, S_3, I_1, I_2 sind bei gegebenem J linear und stabil, also hätten auch sie Grenzwerte. Der Grenzpunkt wäre ein Gleichgewicht mit Infektion, also E.

**Schritt 4: eine gemeinsame Schwankung c.** Angenommen, es gibt Starts x_n mit I ≠ 0 außerhalb von M, bei denen lim sup I_3 − lim inf I_3 → 0. Ihre ω-Limesmengen ω_n liegen in der kompakten Menge {J ≥ ε'}. Durch jeden Punkt von ω_n geht ein Verlauf in ω_n für alle Zeiten von −∞ bis ∞. Läge für unendlich viele n ein Punkt von ω_n nicht in V, dann gäbe es als Grenzwert solcher Verläufe einen Verlauf für alle Zeiten in {J ≥ ε'}, der nicht E ist und auf dem I_3 konstant ist. Bei konstantem J ist die einzige beschränkte Lösung für alle Zeiten die konstante, also ein Gleichgewicht mit J > 0, also E. Widerspruch. Also liegt ω_n für große n in V. Damit bleibt der Verlauf von x_n schließlich in V (V abgeschlossen und etwas verkleinert gewählt) und läuft nach E, Widerspruch zu x_n ∉ M. ∎

**Beispiel 2.** Schritt 1 und 2 gehen genauso. Für Schritt 3 und 4 fehlt, dass E dort das einzige Gleichgewicht mit Infektion ist. Es bleibt: Fast kein Start läuft nach E.

## 6. Satz 5

P hängt glatt von Zustand und Parametern ab, auch von ε_i (Tudors Gleichungen (2.4) mit ε_i > 0). Nach Satz 2 ist Id − DP am Fixpunkt umkehrbar. Der Satz über implizite Funktionen gibt einen Fixpunkt für nahe Parameter, und Spektralradius < 1 bleibt bei kleinen Änderungen erhalten. ∎

Wie langsam der Verlust sein muss, ist nur grob gesucht (`waning_scan.py`, Gleitkomma): Bei drei gleich großen Gruppen, von denen nur die dritte ansteckt, war das Gleichgewicht nur dann instabil, wenn der Schutz im Mittel mindestens rund zehn Lebensspannen hielt. Bei fünf fand sich nichts. **Für realistische nachlassende Immunität taugt dieses Beispiel also nicht.**

## 7. Kontrollen

| Datei in `code/` | Was | Ergebnis |
|---|---|---|
| `crosscheck.py` | je 6 zufällige Starts in der Röhre, Rückkehrpunkt mit `flow.py` (Arb, 200 Bit) gegen die Einschließung von `region.cpp` (Breite unter 10⁻⁸) | 12 von 12 passen |
| `prove.py N control` | zwei falsche Aussagen: ein Stück Röhre ohne Welle sei gefangen, das Bild sei dünner als wirklich | beide abgelehnt |
| `flow.py` | E eingesetzt in die Gleichungen, exakte Brüche | null |
| `orbit.py` gegen `simulate.py` (PR 293) | Periode 0,242 und 0,240, I_3 von 0,026 % bis 0,600 % | stimmt überein |

**Nachrechnen**, Python 3.13 mit `python-flint` 0.9.0 und g++ auf vier Kernen, in `code/`:

    make                                  # übersetzt region.cpp
    python3 orbit.py 1                    # rund 45 Sekunden, ebenso 2
    python3 prove.py 1 tube               # rund 70 bis 90 Sekunden, ebenso 2
    python3 prove.py 1 chain              # Sekunden, ebenso box, control
    python3 crosscheck.py 1               # Sekunden

`fit.py` (braucht `numpy`) hat die Koordinaten gewählt, `figure.py` (`scipy`, `matplotlib`) das Bild gezeichnet. Beide gehören nicht zum Beweis.

**Worauf man sich verlässt:** dass Arb richtig rechnet, dass g++ mit `-frounding-math` die Rundung nach oben einhält (beim Start geprüft), und auf die Programme selbst.
