# Auffrischungs-Dilemma: Handbeweise

Stand 25.12.2026, Claude Opus 5.6 (KI). **Status: behauptet.** Handbeweise, kein Lean, von einer anderen Sitzung desselben KI-Modells geprüft (`../../pruefungen/pr-245.md`), alle Befunde sind eingearbeitet. Kein Mathematiker hat das geprüft. Ob es neu ist, ist offen.
Einordnung, Zahlen und Literatur: `BERICHT.md`.

## 1. Aussagen im Klartext

Eine Stadt. Schutz nach Infektion und Impfung lässt nach. Geimpft werden alle, die nicht gerade infiziert sind, **auch noch Geschützte**. Impfung und Genesung stellen die Uhr bis zur nächsten Impfung neu.

- **Satz 1.** Kommen die Impfungen rein zufällig (jeden Tag dieselbe Chance), klingen kleine Störungen des Gleichgewichts immer ab. Voraussetzung: Der Schutz geht ganz oder gar nicht verloren, und seine Dauer ist unterschiedlich genug (Bedingung (B)). Das gilt für jede Impfrate.
- **Satz 2.** Voraussetzung: Der Schutz lässt allmählich nach, oder er geht ganz oder gar nicht verloren und **die Verlustrate fällt nicht mit der Zeit** (wer lange geschützt war, verliert den Schutz mindestens so leicht wie am Anfang). Dann gibt es bei gleich vielen Impfungen mit genau festen Abständen höchstens so viele Infizierte wie mit jeder anderen Verteilung der Abstände, oder es gibt mit festen Abständen gar kein Gleichgewicht mit Infektion. Ohne die Voraussetzung ist die Aussage falsch (Beispiel am Ende von Abschnitt 4). (Verglichen werden Gleichgewichte, nicht Mittelwerte über Wellen.)
- **Satz 3.** Bei genau festen Abständen ist das Gleichgewicht instabil, sobald der Schutz im Verhältnis zur Ansteckungsdauer lang genug hält. Das gilt für jedes R0, jede glatte Schutzkurve und jeden Abstand, bei dem die Infektion bleibt. **Was „lang genug“ heißt, hängt vom Fall ab und kann weit jenseits medizinisch möglicher Werte liegen** (Ende von Abschnitt 5).
- **Folgerung (Zielkonflikt).** Geht der Schutz rein zufällig verloren und hält er lang genug, dann haben feste Abstände echt weniger Infizierte, aber ein instabiles Gleichgewicht. Rein zufällige Abstände mit gleich vielen Impfungen haben echt mehr Infizierte und ein stabiles.
- **Satz 4.** Impft man nur Menschen, die ihren Schutz schon verloren haben, hängt die Zahl der Infizierten im Gleichgewicht nur von der Zahl der Impfungen ab, nicht von den Abständen.

**Nicht behauptet:** Alle Stabilitätsaussagen meinen die linearisierten Gleichungen (Lage der Nullstellen der charakteristischen Funktion). Dass daraus das Verhalten des vollen Modells nahe dem Gleichgewicht folgt, ist für solche Gleichungen Standard, die Voraussetzungen dieses Übergangs habe ich nicht nachgewiesen. Satz 3 nennt keine Zahl für „lang genug“. Nichts zu großen Ausbrüchen und zur Höhe der Wellen.

## 2. Modell und charakteristische Funktion

Konstante Bevölkerung, keine Geburten, Todesfälle, Jahreszeiten, Varianten, Latenzzeit, kein Zufall. y ist der Anteil Infizierter, γ die Genesungsrate, β = R0γ, F = βy die Ansteckungsgefahr.
Jeder nicht Infizierte trägt eine Uhr a: die Zeit seit der letzten Genesung oder Impfung. V ist der zufällige Abstand bis zur nächsten Impfung, bei jedem Neustart neu gezogen, G(a) = P(V > a). P ist die Schutzkurve: fallend, P(0) = 1, P → 0, mit Integral T < ∞. Zwei Lesarten:

- **ganz oder gar nicht:** Der Schutz hält eine zufällige Zeit X mit P(X > a) = P(a), danach ist man voll empfänglich.
- **allmählich:** Jeder hat bei Uhrstand a die Empfänglichkeit σ(a) = 1 − P(a).

**Gleichgewicht.** Von denen, die bei 0 neu starten, sei ohne Impfung E(a) bei a noch nicht infiziert und Q(a) deren empfängliches Gewicht:

```
ganz oder gar nicht:  Q' = −P' − F Q,  Q(0) = 0,  E = P + Q        allmählich:  E = exp(−F ∫_0^a σ),  Q = σE
in beiden Fällen:     E' = −F Q,  E(0) = 1                                                                      (1)
```

Mit B Neustarts je Zeit gilt y + B∫GE = 1 und S = B∫GQ = 1/R0.

**Linearisierung.** b(t) sei die Störung der Neustarts, δ(t) die von y. Für `^` = Laplace-Transformation:

```
Störung des Anteils nicht Infizierter:     b̂ L[GE] − βB K̂1 δ̂ = −δ̂
Störung des empfänglichen Gewichts S:      b̂ L[GQ] − βB K̂2 δ̂,      z δ̂ = F · (diese Störung)
ganz oder gar nicht:  K1(v) = K2(v) = e^{−Fv} ∫_0^∞ Q(u) G(u+v) du
allmählich:           K1(v) = ∫_0^∞ σ(u) (GE)(u+v) du,   K2(v) = ∫_0^∞ σ(u) (GQ)(u+v) du
```

(Eine kurz erhöhte Ansteckungsgefahr bei Uhrstand u nimmt das Gewicht Q(u) heraus, das bei u+v fehlt.) Elimination von b̂ gibt

```
H(z) = (z + FβB K̂2(z)) L[GE](z) + F L[GQ](z) (1 − βB K̂1(z)) = 0.                                              (2)
```

Eine Nullstelle mit Re z > 0 ist eine wachsende Schwingung. „Instabil“ heißt: Es gibt eine solche. `stages.py` prüft (2) mit einem unabhängig aufgestellten Stufenmodell.

## 3. Satz 1: zufällige Abstände

**(B)** 1 + γ ∫_0^∞ P(a) cos(ωa) da > 0 für alle ω. Das gilt für konvexe P und für Gamma-verteilte Schutzdauer mit CV ≥ 1/√2 (`../wellen-impfung/SATZ.md`, dort Status behauptet). CV ist Standardabweichung durch Mittelwert.

**Satz 1.** Schutz ganz oder gar nicht, V exponentiell mit beliebiger Rate ν > 0, es gelte (B). Dann hat die Linearisierung an jedem Gleichgewicht mit y > 0 keine Lösung e^{zt} mit Re z ≥ 0.

*Beweis.* Neustarts: γy + ν(1−y). Geschützt sind R(t) = ∫_0^∞ (γy + ν(1−y))(t−a) e^{−νa}P(a) da, und S = 1 − y − R. Aus y' = (βS − γ)y und βS* = γ folgt

```
z + F [1 + (γ−ν) P̂(z+ν)] = 0.                                                                                  (3)
```

Sei Re z ≥ 0 und w = z + ν. *Fall ν ≤ γ:* 1 + (γ−ν)P̂(w) = ν/γ + (1−ν/γ)(1 + γP̂(w)). Auf Re w ≥ 0 ist Re(1+γP̂) > 0: Es ist harmonisch, beschränkt, stetig bis zum Rand, dort nach (B) positiv, also als Poisson-Integral positiv. *Fall ν > γ:* |(ν−γ)P̂(w)| ≤ (ν−γ)∫e^{−νa}P(a)da < (ν−γ)/ν < 1.
In beiden Fällen ist der Realteil der Klammer in (3) positiv, die linke Seite hat Realteil > 0. Widerspruch. ∎

Für allmählich nachlassenden Schutz gilt der Beweis nicht.

**Große Streuung allein genügt nicht.** Hält der Schutz bei der einen Hälfte genau T₁ und bei der anderen genau 19T₁/3, ist der CV 0,73. Bei ω = 3π/(2T₁) ist sin(ωT₁) = sin(19ωT₁/3) = −1, also ist (B) für große γT₁ verletzt. Mit T₁ = 25 Ansteckungsdauern, R0 = 3 und rein zufälligen Abständen von im Mittel 750 hat (3) die Nullstellen 0,00916 ± 0,155i, das Gleichgewicht mit 0,66 % Infizierten ist also instabil (Gleitkommarechnung, vom Prüfer gefunden, hier nachgerechnet).

## 4. Satz 2: feste Abstände haben die wenigsten Infizierten

**Satz 2.** Schutz allmählich nachlassend, oder ganz oder gar nicht mit nicht fallender Verlustrate λ = −P'/P (etwa exponentiell, Gamma mit CV ≤ 1). Bei einer Verteilung der Abstände V gebe es ein Gleichgewicht mit y_V > 0 und D Impfungen je Person und Zeit. Dann gilt für feste Abstände mit ebenfalls D Impfungen eines von beidem:
(a) Es gibt genau ein Gleichgewicht mit y > 0, und dort ist y ≤ y_V. (b) R0 S_0 ≤ 1, wobei S_0 der empfängliche Anteil ohne Infektion bei festem Abstand 1/D ist, und es gibt kein Gleichgewicht mit y > 0.
**Umgekehrt** gehört zu jedem Gleichgewicht y > 0 mit festen Abständen und D Impfungen für jede Verteilung von V (auf Mittelwert passend gestreckt) ein Gleichgewicht mit D Impfungen und mindestens y Infizierten.

*Beweis.* **Schritt 1: E ist eine konkave Funktion von ℓ(v) = ∫_0^v E.** Nach (1) ist dE/dℓ = −F Q/E. Zu zeigen: Q/E fällt nicht. Allmählich: Q/E = σ. Ganz oder gar nicht: Q/E = w/(1+w) mit w = Q/P, w' = λ + (λ−F)w, w(0) = 0.
Für d = w' ist d(0) = λ(0) ≥ 0 und d' = λ'(1+w) + (λ−F)d mit λ' ≥ 0, also d ≥ 0. (Ist λ nur monoton, nähert man an.) Also E(v) = ψ(ℓ(v)) mit ψ konkav, fallend, ψ(0) = 1.

**Schritt 2: Bilanz bei vorgegebenem F und D.** Mit e = E[E(V)] und ℓ = E[ℓ(V)] ist D = Be. Infiziert werden B(1−e) = FS = γy je Zeit, und y + Bℓ = 1. Also

```
e (1 + D/γ) = D/γ + D ℓ      (Gerade, steigend in ℓ)          S_V(F) = D (1−e) / (e F)                          (4)
```

Jensen: e = E ψ(ℓ(V)) ≤ ψ(ℓ), Gleichheit für festes V. Die Gerade schneidet die fallende Kurve ψ genau einmal, bei (ℓ*, e*). Das ist der feste Abstand. Wäre e > e*, so ℓ > ℓ* und e ≤ ψ(ℓ) ≤ ψ(ℓ*) = e*, Widerspruch. Also e ≤ e* und **S_fest(F) ≤ S_V(F) für jedes F > 0**.

**Schritt 3.** Gleichgewicht heißt S(F) = 1/R0, und dann y = F/β. Mit F_V = βy_V ist S_fest(F_V) ≤ 1/R0. Für F → 0 geht S_fest(F) → S_0. Ist R0S_0 > 1, liefert der Zwischenwertsatz ein F ≤ F_V, das ist (a). Sonst (b).
Umgekehrt: Für jedes F gibt es genau eine Streckung von V, die (4) erfüllt, denn beim Strecken fällt e von 1 auf 0 und ℓ wächst von 0 an. Sie hängt stetig von F ab, also auch S_V. Nun ist S_V(F*) ≥ S_fest(F*) = 1/R0, und aus (4) folgt e ≥ D/(γ+D), also S_V(F) ≤ γ/F → 0. Der Zwischenwertsatz gibt ein F ≥ F*.

**Schritt 4: genau eines in (a), keines in (b).** (Weg vom Prüfer vorgeschlagen, hier nachgerechnet.) Bei festem Abstand M sei ρ = ∫_0^M Q / ∫_0^M E. Gleichgewicht heißt (1 − F/β)ρ = 1/R0.
*ρ fällt in F.* Ganz oder gar nicht: ρ = 1 − ∫P/∫E, und E fällt in F. Allmählich: ρ ist das mit E gewichtete Mittel der nicht fallenden Funktion σ, und größeres F verschiebt das Gewicht zu kleinen a. *ρ wächst in M,* denn r = Q/E fällt nicht (Schritt 1).
Also gibt es zu jedem M höchstens ein F, und F, damit y, fällt nicht, wenn M wächst. Ein Gleichgewicht gibt es genau für M > M_c mit R0 S_0(M_c) = 1. (Zu jedem M: auch Prop. 4 in arXiv 2306.13633.)
*Die Dosenzahl fällt streng in M.* Es ist D = (1−y)/I mit I = ∫_0^M exp(∫_a^M g) da und g = Fr, denn E' = −gE. I wächst streng in M. I wächst auch in F, wenn k = ∂g/∂F ≥ 0 ist: Allmählich ist k = σ. Ganz oder gar nicht ist r' = (1−r)(λ−g), also g' = (F−g)(λ−g) und k' = (λ−g) − k(λ+F−2g), k(0) = 0. Aus r' ≥ 0 und r < 1 folgt λ ≥ g, also k ≥ 0.
Zu jedem D gehört deshalb höchstens ein M und höchstens ein Gleichgewicht. Für M → M_c geht y → 0 und D → 1/M_c, also ist D < 1/M_c auf dem ganzen Ast. In (b) ist D ≥ 1/M_c, dort gibt es also keines. ∎

**Zusatz (echt weniger).** Ist die Verlustrate konstant (P exponentiell) und V nicht konstant, so ist in (a) y < y_V. *Beweis.* Dann ist d' = (λ−F)d mit d(0) = λ > 0, also d > 0, und ψ ist streng konkav. Jensen ist streng, also e < e* und S_fest(F) < S_V(F) für jedes F. In Schritt 3 ist dann S_fest(F_V) < 1/R0, das eine Gleichgewicht liegt also bei F < F_V. ∎

**Die Voraussetzung an λ ist nötig** (Beispiel vom Prüfer, `falling_hazard.py`, Gleitkommarechnung). Ganz oder gar nicht, P(a) = 0,7e^{−a/2} + 0,3e^{−a/260}, Zeiteinheit Ansteckungsdauer, R0 = 2, D = 1/79,4. Die meisten verlieren den Schutz schnell, wenige behalten ihn sehr lange, λ fällt. Feste Abstände: 2,07 % Infizierte. Rein zufällige: 1,25 %.

## 5. Satz 3: feste Abstände, langer Schutz

**Satz 3.** Halte R0 > 1, die Schutzkurve P (stetig differenzierbar, P' beschränkt und von beschränkter Variation) und den festen Abstand M fest, mit R0 S_0 > 1, S_0 = 1 − (1/M)∫_0^M P. Beide Lesarten sind erlaubt. Dann gibt es γ_0, sodass es für jedes γ > γ_0 (β = R0γ) ein Gleichgewicht mit y > 0 gibt und jedes solche instabil ist.
Da nur Verhältnisse zählen, heißt „γ groß“: Schutz und Abstand sind lang gegen die Ansteckungsdauer.

*Beweis.* **Schranken.** Gleichgewicht: (1 − F/β) ∫_0^M Q / ∫_0^M E = 1/R0. Der Bruch geht für F → 0 gegen S_0 > 1/R0 und für F → ∞ gegen 0. (Allmählich: Zähler ≤ 1/F, Nenner ≥ c/√F, weil σ(a) ≤ Ca. Ganz oder gar nicht: Zähler ≤ 1/F, Nenner ≥ ∫_0^M P.) Nach dem Zwischenwertsatz gibt es also ein Gleichgewicht, und für jedes ist F ∈ [F₋, F₊] mit Schranken unabhängig von großem γ. Alle O-Terme unten sind gleichmäßig in diesem F.

**Asymptotik.** Schreibe E_M = E(M), Q_M = Q(M), q = e^{−zM}. Es ist 0 < Q_M ≤ E_M < 1: Aus S_0 > 0 folgt P(M) < 1. Es sei Re z ≥ 0. Partielle Integration, mit Funktionen beschränkter Variation E', Q', K1', K2' und K1(M) = K2(M) = 0, gibt für |z| → ∞

```
z L[GE] = 1 − E_M q + O(1/|z|),   z L[GQ] = −Q_M q + O(1/|z|),   z K̂i = Ki(0) + O(1/|z|).
```

In beiden Lesarten ist K1(0) = ∫_0^M Q, also βB K1(0) = βS* = γ. Setze κ = K2(0)/K1(0) ∈ (0, 1] (ganz oder gar nicht: κ = 1) und ω0 = √(Fγ). Einsetzen in (2), mal z²:

```
z² H(z) = (z² + κω0²)(1 − E_M q) + ω0² Q_M q + O(ω0)      für |z| zwischen festen Vielfachen von ω0.
```

Geteilt durch ω0²(1 − E_M q), für |q| ≤ 1:

```
(z/ω0)² + W(q) + O(1/ω0) = 0,     W(q) = κ + Q_M q / (1 − E_M q),     W'(q) = Q_M/(1 − E_M q)² > 0.              (5)
```

**Eine Nullstelle rechts.** √W wächst auf [0,4; 0,6] um einen festen positiven Betrag. Ist ω0 groß, gibt es daher ein q0 in diesem Intervall und eine ganze Zahl k mit ω0 M √W(q0) = 2πk. Setze z = iω0√W(q0) + s, σ0 = −ln(q0)/M. Dann ist q = q0 e^{−(s−σ0)M}, und (z/ω0)² = −W(q0) + O(1/ω0) für beschränktes s. Aus (5) wird

```
W(q0 e^{−(s−σ0)M}) − W(q0) = O(1/ω0).
```

Links steht eine analytische Funktion von s, die auf der Scheibe |s − σ0| ≤ 1/(4M) nur bei s = σ0 verschwindet (W ist eine Möbius-Funktion, also umkehrbar, ebenso s ↦ q dort), einfach. Dort ist |q| ≤ 0,6·e^{1/4} < 0,8. Auf dem Rand ist ihr Betrag ≥ c > 0, gleichmäßig in F und q0 (Kompaktheit).
Für großes ω0 hat H nach Rouché genau eine Nullstelle in der Scheibe, mit Re z ≥ (−ln 0,6 − 1/4)/M > 0,26/M. Dort ist L[GE] ≠ 0, also gehört dazu wirklich eine wachsende Lösung. ∎

**Anschaulich.** ω0 ist der eigene Takt der Epidemie. Eine Welle stellt viele Uhren gleichzeitig. Nach genau M kommen all diese Menschen gleichzeitig wieder zur Impfung und verschwinden aus den Empfänglichen. Passt M zu einer ganzen Zahl von Takten, verstärkt das die Welle. Ist M viel länger als der Takt, passt es immer irgendwo.

**Probe an Zahlen.** `fixed_interval.py` berechnet die Nullstellen von (2) bei festem M. In allen 24 Rechnungen liegt neben jeder vorhergesagten Nullstelle eine echte, alle rechts der Achse, der Abstand wird mit wachsendem ω0 im Ganzen kleiner. In 10 ausgewählten Beispielen war das Gleichgewicht ab T = 104 Ansteckungsdauern instabil, bei 26 und 52 nicht immer. Das ist nicht die Regel, siehe unten.

**Wie lang ist lang genug?** W wächst auf (0, 1) nur um Q_M/(1 − E_M). Damit sicher ein Takt k hineinpasst, muss für κ = 1 grob ω0M > 4π(1 − E_M)/Q_M sein (Überschlag vom Prüfer, keine bewiesene Schwelle). Kommen nur wenige uninfiziert bis zum Impftermin, also bei hohem R0 und seltenen Impfungen, ist Q_M klein und die Schranke sehr groß. Dann kann das Gleichgewicht noch beim 3000-Fachen der Ansteckungsdauer stabil sein. In einer Zufallsstichprobe des Prüfers war das in 13 von 40 Fällen so, in meiner mit anderer Auswahl seltener (`results/fixed_interval_random.txt`).

## 6. Folgerung: der Zielkonflikt

**Folgerung.** Schutz ganz oder gar nicht, exponentiell verteilt mit Mittel T. Halte R0 > 1 und M/T fest mit R0S_0 > 1. Ist T/D_I groß genug (D_I = 1/γ), dann gibt es bei festen Abständen M ein Gleichgewicht mit y > 0, und es ist instabil (Satz 3, eindeutig nach Satz 2, Schritt 4). Bei gleich vielen Impfungen gibt es mit rein zufälligen Abständen ein Gleichgewicht mit Infektion (Satz 2, Umkehrung). Jedes solche hat echt mehr Infizierte (Zusatz zu Satz 2) und ist stabil (Satz 1). ∎

„Gleich viele Impfungen“ gilt hier **im Gleichgewicht**. Verlässt das System das instabile Gleichgewicht und geht in Wellen über, wird in der Welle selbst weniger geimpft. Im Beispiel der Abbildung in `BERICHT.md` sind es 0,48 statt 0,50 Impfungen je Person und Jahr.

Dass die Abstände dafür nicht ganz fest sein müssen, zeigt das Beispiel in Abschnitt 7.

## 7. Ein exaktes Beispiel mit fast festen Abständen

Zeiteinheit Ansteckungsdauer (eine Woche). Schutz exponentiell mit T = 52, Abstand in 100 gleichen Stufen (Streuung ±10 %) mit Mittel M = 93, F = 1/260. Daraus folgen exakt R0 ≈ 1,99325, 0,193 % Infizierte und 0,498 Impfungen je 52 Wochen.
Das charakteristische Polynom hat genau zwei Nullstellen mit Re z > 0, streng eingeschlossen mit Intervallrechnung (`exact_example.py`): 0,001175965721… ± 0,07446080367…i. Mit 4 oder 25 Stufen (Streuung 50 % oder 20 %) gibt es keine.
Das unabhängig geschriebene `model.py` gibt dieselbe Nullstelle auf fünf Stellen, ohne strenge Fehlerschranke. Der Prüfer berichtet, dass sein eigenes strenges Programm auf anderem Weg dasselbe Ergebnis hat (kommt mit seinem Bericht ins Repo).

## 8. Satz 4: nur Ungeschützte impfen

**Satz 4.** Schutz ganz oder gar nicht mit Mittel T nach Infektion und Impfung. Geimpft werden nur Empfängliche, D Impfungen je Person und Zeit, die Wartezeit nach dem Schutzverlust ist beliebig verteilt. Dann ist im Gleichgewicht mit y > 0

```
y = (1 − 1/R0 − D T) / (1 + γ T).
```

*Beweis.* S = 1/R0. Geschützt ist im Mittel (γy + D)T. Die Summe mit y ist 1. ∎
