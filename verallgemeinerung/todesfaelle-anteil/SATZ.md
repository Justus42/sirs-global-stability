# Todesfälle durch die Krankheit, Ansteckung nach Anteil: Jeder Verlauf läuft ins Gleichgewicht

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweis von Hand, nicht in Lean. Ein Prüfer (Claude Opus 5.6 in anderer Sitzung) hat ihn am Stand `b986dcb` gelesen: Hauptsatz bestanden, in Abschnitt 6 fehlten Voraussetzungen (`pruefungen/pr-090.md`).
Seine Hinweise sind danach eingearbeitet. Kein Mathematiker hat das gelesen. Für eine einzelne Stadt ist der Satz sehr wahrscheinlich bekannt, für Netze ist kein Beweis gefunden (Abschnitt 7).
Nach der Prüfung geändert: nur Angaben zur Literatur (Abschnitte 1, 6, 7 und 9), nicht der Beweis.
Exakt nachgerechnet sind nur die Ableitungsformeln (6), (8) und (9). Rechnungen in Gleitkomma sind Hinweise, keine Belege.

## 1. Antwort

Das ist Modell C aus `verallgemeinerung/todesfaelle/SATZ.md`, dort bis dahin global offen. Städte mit konstantem Zustrom Λ_i, Todesfälle durch die Krankheit mit Rate d_i, Ansteckung nach dem Anteil der Infizierten:

```
x_i' = Λ_i − μ_i x_i + δ_i z_i − x_i f_i          N_i = x_i + y_i + z_i  (schwankt)
y_i' = x_i f_i − r_i y_i                          f_i = Σ_j W_ij y_j/N_j
z_i' = γ_i y_i − e_i z_i                          r = γ + d + μ ,   e = δ + μ
```

**Voraussetzungen:** Λ, μ, γ, δ > 0 und d ≥ 0, je Stadt verschieden, W ≥ 0 irreduzibel (bei einer Stadt W > 0), Start mit x, y, z ≥ 0 und N_i > 0. R0 ist der Spektralradius der Matrix W_ij/r_j.

**Satz.**
- **R0 > 1:** Es gibt genau ein Gleichgewicht mit Infizierten. Jeder Verlauf mit mindestens einem Infizierten läuft dorthin, und es ist stabil.
- **R0 ≤ 1:** Die Infektion stirbt aus, jeder Verlauf läuft nach (Λ_i/μ_i, 0, 0).

Es gibt keine Zusatzbedingung an d, an die Raten oder an das Netz. Eine einzelne Stadt ist enthalten.
Nicht abgedeckt: δ = 0, eigene Sterberate der Immunen, Wanderung, Latenzzeit.

**Nebenergebnis (Abschnitt 6):** Im Modell mit Geburten b_i N_i (Modell B, mit eigener Definition von R0) wird die Bedingung d_i ≤ b_i ersetzt durch die schwächere d_i i_i* ≤ b_i + min(b_i, δ_i(1 − i_i*)).
Das zählt nur für Netze. Für eine einzelne Stadt gilt die Aussage nach der Literatur ohne jede solche Bedingung.

## 2. Bezeichnungen

Der Stadtindex fehlt, wo nur eine Stadt vorkommt. `*` ist das Gleichgewicht.

```
s = x/N    i = y/N    ρ = z/N    (s + i + ρ = 1)        ν = Λ/N       g = γ + dρ      S = N + (d/γ) z = N g/γ
σ = s/s*   w = i/i*   κ = ρ/ρ*   q = ν/ν* = N*/N        F = f/f*      A = ν + δρ      J = s* f*
h(t) = t − 1 − ln t ≥ 0          G(a, b) = a − b − b ln(a/b) ≥ 0
```

Die Anteile und N erfüllen

```
s' = ν(1 − s) + δρ − s f + d s i       i' = s f − (γ + d + ν) i + d i²       ρ' = g i − (δ + ν)ρ                (1)
N'/N = ν − μ − d i                     L := S'/S = Λ/S − μ − (dδ/γ) z/S = [γ(ν − μ) − e dρ]/g                   (2)
```

und im Gleichgewicht gilt `J = r i*`, `eρ* = γ i*`, `ν* = μ + d i*`, `J = ν* + δρ* − μ s*`.

**Der entscheidende Punkt:** S' hängt nur von S und z ab, nicht von f und nicht direkt von y. Sei d > 0. Bei festem S ist S' > 0 genau dann, wenn z < z_0(S) = γ(Λ − μS)/(dδ) ist. Bei festem S ist auch ρ = z/(S − (d/γ)z)
streng wachsend in z. Also gibt es eine Schwelle für ρ:

```
ρ_0(S) = γ(Λ − μS) / ( d(eS − Λ) ) ,   abgeschnitten auf [0, 1]:   1 für S ≤ Λ(γ + d)/(de + γμ) ,   0 für S ≥ Λ/μ .      (3)
```

ρ_0 ist stetig und monoton fallend, ρ_0(S*) = ρ*, und für alle Zustände gilt **L·(ρ_0(S) − ρ) ≥ 0**.

## 3. Die Funktion

Für Städte mit d > 0, mit k_0 = 1 + (ν* − δ i*)/e > 0 (weil δ i* < e ist):

```
U = G(s, s*) + G(i, i*) + ∫_{ρ*}^{ρ} [ d(t − ρ*) + δρ*(1 − ρ*/t) ]/(γ + dt) dt
    + (ν*/d) G(N/N*, 1) + (ν* g*/(ed)) G(S/S*, 1) + k_0 ∫_{S*}^{S} (ρ* − ρ_0(t)) dt/t .                        (4)
```

Alle sechs Glieder sind ≥ 0, das letzte, weil ρ_0 fällt. U ist stetig differenzierbar auf {x, y, z > 0}, U = 0 nur im Gleichgewicht, und U → ∞, wenn der Zustand dort jede kompakte Menge verlässt
(das vierte Glied hält N, die ersten drei halten s, i und ρ von null weg).

Im Netz ist `V = Σ_i c_i U_i`. Dabei ist c > 0 wie im Hauptsatz so gewählt, dass β_ij = c_i s_i* W_ij i_j* gleiche Zeilen- und Spaltensummen hat (Σ_j β_ij = c_i J_i).

## 4. Beweis für R0 > 1

**Schritt 1, Gleichgewicht.** Bei festem f_i > 0 ist x = r y/f, z = γy/e, also i = f/(r + (1 + γ/e) f) =: Φ_i(f). Λ legt danach N fest. Gesucht ist i_i = Φ_i(Σ_j W_ij i_j) mit i > 0. Φ_i ist wachsend, streng konkav, beschränkt, Φ_i'(0) = 1/r_i.
Eine solche monotone, streng subhomogene Abbildung hat bei R0 > 1 genau einen positiven Fixpunkt (Beweis wie in `erweiterung/SATZ.md`, Abschnitt 5, Punkt 1).

**Schritt 2, Ableitung.** Behauptung: Für eine Stadt mit d > 0 und beliebiges f > 0 ist

```
U' = J [ (F − ln F) − (w − ln w) ] − J h(σF/w) − D                                                              (6)

D  = ν* [ h(1/σ) + (1 − s)(q − 1)(1/σ − 1/q) ]
   + δρ*[ h(1/σ) + (1 − s)(κ − 1)(1/σ − 1/κ) ]
   + μ s* h(σ)  +  (μν*(1 − s*)/(d i*)) (q − 1)²/q  +  k_0 L (ρ_0(S) − ρ) .                                      (5)
```

Rechenweg:

1. Aus (1): (1 − 1/σ)s' + (1 − 1/w)i' = J[(F − ln F) − (w − ln w)] − J h(σF/w) − D_1 mit
   `D_1 = J ln σ + A(1/σ − 1) + μs*(σ − 1) − (ρ − ρ*) N'/N`.
2. Wegen (ln g)' = L − N'/N macht das Glied d(t − ρ*)/(γ + dt) in U daraus `D_2 = J ln σ + A(1/σ − 1) + μs*(σ − 1) − (ρ − ρ*) L`.
3. Die übrigen Glieder von U liefern
   `D = D_2 − δρ*(1 − 1/κ)ρ'/g + (ν*/d)(1 − 1/q)N'/N + [ k_0(ρ_0 − ρ*) + (ν*g*/(ed))(1 − S/S*) ] L`.
4. Umordnen gibt (5). Man setzt J = ν* + δρ* − μs* ein und ersetzt i durch 1 − s − ρ. Die Glieder mit (q − 1)(κ/q − 1), mit L und mit i* lassen sich danach so zusammenfassen, dass
   nur ein Quadrat (q − 1)² und ein Vielfaches von L·(ρ_0(S) − ρ) übrig bleiben. Von Hand ist das lang. `identity.py symbolic` bestätigt (6) **exakt als Identität rationaler Funktionen**, direkt aus den Gleichungen für x', y', z'.

**Schritt 3, das Netz.** Es ist J_i F_i = Σ_j s_i* W_ij i_j* w_j. Setzt man in (6) für jede Verbindung ihren eigenen Logarithmus ein, erhält man

```
V' = − Σ_ij β_ij h( σ_i w_j/w_i ) − Σ_i c_i D_i .                                                               (7)
```

Die Glieder β_ij(w_j − w_i) und β_ij(ln w_i − ln w_j) heben sich auf, weil Zeilen- und Spaltensummen gleich sind.

**Schritt 4, D ≥ 0.** Für jedes q > 0 ist

```
(q − 1)(1/σ − 1/q) = q/σ + 1/q − 1/σ − 1 ≥ 2/√σ − 1/σ − 1 = −(1 − 1/√σ)² ,      h(1/σ) = (1 − 1/√σ)² + 2 h(1/√σ) .
```

Also ist die erste Klammer in (5) mindestens `2h(1/√σ) + s(1 − 1/√σ)² ≥ 0`, und ebenso die zweite, mit κ statt q. Die drei übrigen Glieder sind ≥ 0, das letzte nach (3).

*Gleichheit:* D = 0 verlangt σ = 1, dann (1 − s*)(q − 1)²/q = 0 und (1 − s*)(κ − 1)²/κ = 0, also q = κ = 1. Dann ist s = s*, ρ = ρ*, N = N*, also auch i = i*. **D = 0 gilt nur im Gleichgewicht der Stadt.**

**Schritt 5, Schluss, wenn alle d_i > 0.** Λ > 0 macht sofort x > 0. Über das irreduzible W erreicht die Infektion jede Stadt, γ > 0 macht z > 0. Ab einem t_0 > 0 liegt der Verlauf also in {x, y, z > 0}. Dort ist V endlich, nach (7) fallend, und
{V ≤ V(t_0)} ist kompakt. V' < 0 außerhalb des Gleichgewichts. Also ist V eine strenge Lyapunov-Funktion, das Gleichgewicht ist stabil, und jeder solche Verlauf läuft hinein. ∎

**Schritt 6, Städte mit d = 0.** Dort ist N' = Λ − μN, also läuft N von selbst gegen N* = Λ/μ, und ν* = μ. Setze
`U = G(s, s*) + G(i, i*) + (δρ*/γ) G(ρ, ρ*)` und M = ν − ν*. Dieselbe Rechnung gibt (6) mit

```
D = μ h(1/σ) + δρ*[ h(1/σ) + (1 − s)(κ − 1)(1/σ − 1/κ) ] + μs* h(σ) + M [ 1/σ − 1 − (1 − δρ*/γ)(ρ − ρ*) ] .       (8)
```

Es ist 1/σ ≤ 2h(1/σ) + 2, denn h(t) ≥ t/2 − ln 2. Ab einem t_1 ist |M| ≤ μ/4 in allen diesen Städten, und das bleibt so. Danach ist D ≥ (μ/2) h(1/σ) + δρ*[…] − C|M| mit einer festen Zahl C, und |M| ≤ C'|N − N*|.
Wegen |N − N*|' = −μ|N − N*| ist mit genügend großem C_1

```
V + C_1 Σ_{d_i = 0} |N_i − N_i*|
```

dort streng fallend außerhalb des Gleichgewichts (D ohne das letzte Glied ist null nur bei σ = κ = 1). Für Städte mit d = 0 enthält U kein Glied in N. Die kompakte Menge entsteht trotzdem, weil N dort ab t_1 im festen Band |ν − ν*| ≤ μ/4 um N* bleibt.
In diesem Band, das eine Umgebung des Gleichgewichts enthält, gilt auch das Argument zur Stabilität. Der Rest geht wie in Schritt 5. ∎

## 5. Beweis für R0 ≤ 1

Sei u > 0 der Perron-Vektor mit Σ_j W_ij u_j = R0 r_i u_i ≤ r_i u_i und θ = max_i i_i/u_i. Für eine Stadt, in der das Maximum liegt, ist f_i ≤ r_i i_i und s_i ≤ 1 − i_i, also nach (1)

```
i_i' ≤ i_i [ (1 − i_i) r_i − (r_i + ν_i − μ_i) + d_i i_i ] = − i_i [ (γ_i + μ_i) i_i + ν_i − μ_i ] .
```

Aus N' ≤ Λ − μN folgt N ≤ Λ/μ + N(0)e^{−μt}, also ν − μ ≥ −C e^{−μt}. Damit ist θ' ≤ −aθ² + Cθ e^{−μ_min t} mit einem a > 0 (obere rechte Ableitung), und θ → 0. N ist beschränkt, also y → 0, dann z → 0 und N → Λ/μ. ∎

## 6. Nebenergebnis: Geburten statt Zustrom (Modell B)

**Modell und Voraussetzungen.** Wie in Abschnitt 1, aber mit b_i N_i statt Λ_i. Es ist b, γ, δ > 0 und d ≥ 0, je Stadt verschieden, und W ≥ 0 irreduzibel. Die natürliche Sterberate μ_i ist innerhalb einer Stadt für alle drei Gruppen gleich, dann
hebt sie sich in den Anteilen heraus. **R0 ist hier der Spektralradius von W_ij/(γ_j + d_j + b_j)**, mit b statt μ, also nicht das R0 aus Abschnitt 1. Betrachtet werden nur die Anteile s, i, ρ. Die Stadtgrößen selbst wachsen oder schrumpfen.

In (1) ist also ν durch die feste Geburtenrate b ersetzt, N kommt nicht vor. Existenz, Eindeutigkeit und lokale Stabilität stehen in `todesfaelle/SATZ.md`, Abschnitt 4. Sei m = b − d i* und e = δ + m > 0 (dort gezeigt). Mit

```
U = G(s, s*) + G(i, i*) + ∫_{ρ*}^{ρ} [ d(t − ρ*) + δρ*(1 − ρ*/t) ]/(γ + dt) dt
```

gilt (6) mit (exakt nachgerechnet in `identity.py`)

```
D = b h(1/σ) + δρ*[ h(1/σ) + (1 − s)(κ − 1)(1/σ − 1/κ) ] + m s* h(σ) + (d/g)(e − δ i*)(ρ − ρ*)² .                (9)
```

**Aussage.** Ist dieses R0 > 1 und in jeder Stadt **d i* ≤ b + min(b, δ(1 − i*))**, dann läuft jeder Verlauf der Anteile mit mindestens einem Infizierten ins Gleichgewicht. Das gilt insbesondere für d i* ≤ b, also auch für d ≤ b (Satz 2 dort).

*Beweis.* e ≥ δi* ist die Bedingung mit δ(1 − i*). Für m ≥ 0 ist damit D ≥ 0. Für −b ≤ m < 0 genügt s* h(σ) ≤ h(1/σ) für 0 < σ ≤ 1/s*. Für σ ≤ 1 gilt h(σ) ≤ h(1/σ). Für σ ≥ 1 ist s* ≤ 1/σ, und
φ(σ) = h(1/σ) − h(σ)/σ hat φ(1) = 0 und φ' = h(σ)/σ² ≥ 0. D = 0 verlangt, dass die zweite Klammer null ist, also σ = κ = 1. Schluss wie in Schritt 5. ∎

**Eine einzelne Stadt braucht die Bedingung nicht.** Das ist bekannt, nicht hier bewiesen: Razvan 2001, arXiv math/0009223, Theorem 3.6 [V, ausgelesener Text] zeigt für die Anteile, dass bei R0 ≤ 1 die Infektion verschwindet und bei R0 > 1 jeder Verlauf mit
Infizierten in das eine Gleichgewicht läuft. Unser Modell B mit einer Stadt ist dort der Fall b_0 = b_1 = b_2 = b, β_1 = β_2 = 0, ε_1 = d, ε_2 = 0, mit demselben R0 = W/(γ + d + b). Dieser Fall geht auf Busenberg und van den Driessche 1990 zurück [Z].
Der Beweis dort schließt Kreisläufe in der Ebene aus und überträgt sich nicht unmittelbar auf Netze.

**Offen bleibt nur das Netz mit mindestens zwei Städten.** Immer gilt d i* < b + δ, offen ist dort also der Bereich zwischen der Bedingung und dieser Grenze.

## 7. Was bekannt ist

Nachgetragen am 22.12.2026 aus `literatur/2026-12-22_volltexte-li-tang.md` und `literatur/2026-12-22_f-und-todesfaelle-anteil.md`. [V] Volltext, [A] nur Abstract oder Suchauszug, [Z] aus zweiter Hand. Kein MathSciNet, kein Google Scholar.

- **Eine Stadt, Hauptsatz: sehr wahrscheinlich seit 2004 bekannt.** Chen Junjie 2004 (Appl. Math. J. Chinese Univ. Ser. B 19, 101–108, doi 10.1007/s11766-004-0027-8) [A, **Volltext liegt nicht vor**]: feste Zuwanderung, oberhalb der Schwelle globale Stabilität
  auch für Ansteckung nach Anteil. Dass Tod durch die Krankheit enthalten ist, steht in einer zitierenden Arbeit [Z]. Ob Chen Bedingungen an die Raten stellt, ist nicht geklärt. **Für eine Stadt wird hier keine Neuheit behauptet.**
- **Eine Stadt, unter Bedingung:** Vargas-De-León 2011 (Chaos Solitons Fractals 44, 1106–1110). Nach Tang, Teng, Abdurahman 2017, S. 2 [Z], ist es dasselbe Modell, und die Bedingung lautet in unseren Bezeichnungen d ≤ μ + 2δ.
- **Eine Stadt, Geburten b·N (Modell B): bekannt, ohne Zusatzbedingung.** Busenberg und van den Driessche 1990 (J. Math. Biol. 28, 257–270, doi 10.1007/BF00178776) [Z], verallgemeinert von Razvan 2001, arXiv math/0009223, Theorem 3.6 [V]. Siehe Abschnitt 6.
- **Eine Stadt, Ansteckung nach Anzahl:** Thieme und van den Driessche 1999, Theorem 5.1 (Autorenfassung, ausgelesener Text) zeigen dort die globale Stabilität ohne Zusatzbedingung. Sie setzen das Massenwirkungsgesetz voraus,
  **unser Fall mit Anteilen ist dort nicht enthalten**. Ihr Weg (Reduktion auf eine Integralgleichung für I) braucht, dass y'/y linear in den Anzahlen ist.
- **Mena-Lorca und Hethcote 1992** (J. Math. Biol. 30, 693–716), nicht gelesen. Nach Tang, Teng, Abdurahman 2017 [Z] geht es dort um lokale und globale Stabilität bei beiden Arten der Ansteckung.
- **Viele Städte, Anteil und Todesfälle zugleich: kein Beweis gefunden.** Am nächsten kommen Li, Wang, Zhao 2026 (doi 10.1007/s12190-026-02864-2) [V]. Sie beweisen die globale Stabilität bei R0 > 1 **nur ohne Todesfälle** und auch dann nur unter Bedingungen (Theorem 4 bis 6).
  Den Fall mit Todesfällen nennen sie als Grenze ihrer Arbeit (S. 37). **Unser Satz beantwortet das nicht:** Dort hängen die Kontakte zwischen den Gruppen selbst von allen N_k ab, hier ist W fest. Beide Modelle stimmen mit Todesfällen nur überein, wenn die Gruppen
  gar keinen Kontakt zueinander haben, also eine Stadt für sich.

## 8. Nachgerechnet, mit Kontrollen

Programme vom selben Verfasser wie der Beweis. `sh run_all.sh`, unter einer Minute, Ausgaben in `results/`.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `identity.py symbolic` | (6) mit (5) und (6) mit (9), exakt als rationale Funktionen, ausgehend von den Differentialgleichungen | stimmen | falsches Gewicht: Abweichung an 40 von 40 Punkten |
| `check_theorem.py` | V' in 400 Netzen mit 1 bis 5 Städten, 1,2 Mio. Zustände, ein Drittel mit y nahe 0 in allen Städten (bis 10⁻⁹) | nie > 0 (Schwelle: 10⁻¹⁰ der Summe der Beträge), (7) stimmt auf 10⁻¹⁰ | je ein Glied von U weggelassen: 2 (ρ_0), 52 (S), 184 (N) und 84 (ρ) Netze mit V' > 0 |
| `check_theorem.py sim` | 60 Verläufe mit R0 > 1 und wenigen Infizierten, 40 mit R0 < 1 | V fällt, Ende im Gleichgewicht. Bei R0 < 1 verschwindet die Infektion | keine eigene. Die Rechenart erkennt in `todesfaelle/hints.py` das instabile Modell D |
| `attack.py` | sucht mit 750 lokalen Minimierungen bei extremen Raten nach D < 0, Formel aus Schritt 2, Punkt 3, 60 Stellen | nie < 0 | ohne das Glied mit ρ_0: 16 von 250 negativ |

**Grenzen der Numerik.** `check_theorem.py` zieht immer d > 0. Städte mit d = 0 hat der Verfasser nur an Formel (8) geprüft, der Prüfer auch mit Verläufen. Für das Glied mit ρ_0 ist die Suche mit Zufallszuständen schwach,
die Kontrolle schlägt nur in 2 von 400 Netzen an. Besser erfasst es `attack.py`. Der Beleg ist hier der Beweis, nicht die Numerik.

Formel (8) ist an 40 zufälligen rationalen Punkten exakt bestätigt, vom Prüfer auch symbolisch. Nur von Hand: Schritt 1, Schritt 3 bis 6 (ohne die Formeln) und Abschnitt 5.

## 9. Schwache Stellen und nächster Schritt

1. Gelesen hat den Beweis nur ein Prüfer desselben Modells, das kann dieselben blinden Flecken haben. Beim nächsten Lesen zuerst angreifen: (3) mit der Behauptung L(ρ_0(S) − ρ) ≥ 0 an den Rändern, Schritt 4, dann Schritt 6.
2. Benutzt, nicht bewiesen: Existenz und Eindeutigkeit der Lösungen, Perron-Frobenius, der Fixpunktsatz in Schritt 1, der Satz von Lyapunov.
3. Vargas-De-León nannte 2011 für eine Stadt nur ein Teilergebnis, Chen hatte 2004 laut Abstract schon mehr. Bis Chens Volltext vorliegt, ist nicht klar, was für eine Stadt genau bewiesen war.
4. Lean: gut geeignet, aber erst nach dem Literaturbericht. Der Kern ist eine rationale Identität und eine Ungleichung mit zwei Quadraten. Aufwendiger sind das Integral über ρ_0 und Städte mit d = 0.
5. Offen: δ = 0, eigene Sterberate der Immunen, Modell B im Restbereich bei mindestens zwei Städten.
