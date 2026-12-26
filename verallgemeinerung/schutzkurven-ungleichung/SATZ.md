# Zu (∗): Gegenbeispiel, Grenze, Zwischenungleichung. Herleitungen

26.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handrechnung, dazu gesicherte und ungesicherte Rechnungen, jeweils gekennzeichnet. Von einer anderen Sitzung desselben KI-Modells gelesen (`../../pruefungen/pr-348.md`), deren Befunde sind eingearbeitet. Von keinem Mathematiker gelesen. Bezeichnungen wie in [K] = `../schutzverlauf-klasse/SATZ.md`. Es ist S = 1 − P∗J, P(t) = P(ζ > t), P(0+) = 1, T = E ζ, p die Dichte von ζ, und

```
Psi = ⟨ln S⟩ + ln⟨J/S⟩ − ln⟨J⟩ .        (∗) sagt Psi ≥ 0.
```

## 1. Ein scharfer Stoß je Periode

Periode τ, Stoßgröße m, S+ und S− die Werte nach und vor dem Stoß. Dann ist ⟨J/S⟩ = (1/τ)ln(S−/S+), ⟨J⟩ = m/τ, S− − S+ = m. Ist F die Verteilungsfunktion von ζ mod τ, auf [0,1] skaliert, so ist S = m(s + F(t/τ)) mit s = S+/m, und

```
Psi = ∫_0^1 ln(s + F(x)) dx + ln ln(1 + 1/s) .                                                     (1)
```

Jedes s > 0 kommt vor: m = 1/(s + Σ_{k≥0} P(kτ)). Also: **(∗) verlangt, dass das geometrische Mittel von S mindestens das logarithmische Mittel von S+ und S− ist.** Ist F fast eine Stufe bei 1/2, geht das geometrische Mittel gegen √(S+S−), und das liegt unter dem logarithmischen.

*Scharfe Stöße sind erlaubt:* Verschmiert man den Stoß auf eine kurze Zeit, konvergieren alle drei Mittel. Eine strenge Verletzung bleibt also für beschränktes J bestehen.

**Folgerung.** Ist P konvex (p fällt nie), gilt (∗) für gleiche Stöße in gleichem Abstand. Denn F ist dann konkav, also F(x) ≥ x, und ∫ln(s+x)dx ist der Logarithmus des identrischen Mittels, das mindestens das logarithmische ist. ∎

## 2. Gegenbeispiel (Konstruktion der Beweis-Sitzung)

A > 0, q = tanh A, 0 < w ≤ 2/π, δ = 1/(1 + Aw). Mit Wahrscheinlichkeit 1−δ ist ζ = n + wΔ, n ungerade mit Gewicht q^n/(nA), Δ dreiecksverteilt auf (−1,1). Mit Wahrscheinlichkeit δ ist ζ exponentiell mit Rate π. (Σ q^n/n über ungerade n ist artanh q = A.)

**Re P̂(iω) ≥ 0 für alle ω.** Es ist ω·Re P̂(iω) = E sin(ωζ), und Σ_{n ungerade} q^n sin(nω)/n = ½·arctan(2q sin ω/(1−q²)). Also

```
E sin(ωζ) = (1−δ)/(2A) · arctan(2q sin ω/(1−q²)) · (sin x/x)² + δ·πω/(ω²+π²) ,     x = wω/2 .
```

Für 0 < ω ≤ π sind beide Teile ≥ 0. Für ω > π ist der erste mindestens −(1−δ)/A · (π/4) · (sin x/x)². Mit δ/(1−δ) = 1/(Aw) genügt

```
(sin x/x)² · w(ω²+π²)/(4ω) = sin²x/(2x) + (sin x/x)² · π²w²/(8x) ≤ 1 .
```

Es ist sin²x/x ≤ min(x, 1/x) ≤ 1 und x ≥ πw/2, die Summe also höchstens 1/2 + πw/4 ≤ 1. ∎

**Verletzung.** Periode 2. Mit y = t − 1 ist F = (1−δ)·(Verteilungsfunktion des Dreiecks bei y/w) + δ(1−e^{−πt})/(1−e^{−2π}). Einsetzen in (1):

| A | w | s | Psi, Kugelarithmetik (`certify_arb.py`) | obere Schranke, Treppensummen (`certify_steps.py`) |
|---|---|---|---|---|
| 10 (Kontrolle) | 3/10 | 1/10 | +0,2800 | +0,2803 |
| 60 | 9/25 | 9/100 | **−0,01165** | **−0,01158** |
| 100 | 1/3 | 1/25 | **−0,07036** | **−0,07028** |
| 1000 | 1/5 | 1/500 | **−0,54818** | **−0,54802** |

Beide Schranken sind gesichert, die Programme benutzen verschiedene Bibliotheken und verschiedene Verfahren, stammen aber beide von mir. `direct.py` vergleicht die Formeln für kleines A mit der direkten Rechnung aus der Definition: P̂ stimmt auf 10⁻⁵, Psi auf 10⁻³ (dort Stoß der Breite 0,002).

**Schwelle** (Gleitkomma, nicht abgelegt): Mit δ = 1/(1+Aw) beginnt die Verletzung zwischen A = 50 und 55. Mit dem kleinsten δ, das Re P̂ ≥ 0 noch erlaubt, unter A = 25.
**Größe:** E ζ ≈ sinh(2A)/(2A), bei A = 60 etwa 5·10⁴⁹, bei A = 25 etwa 5·10¹⁹.

## 3. Wie lang muss der Auslauf sein?

`long_tail.py` sucht bei einem Stoß je Periode das beste P mit Re P̂ ≥ 0 und ζ ≤ k_max Perioden (lineare Programme, Gleitkomma, N Zellen je Periode, Bedingung auf einem Frequenzraster). Kleinstes gefundenes Psi:

| k_max | 10² | 10⁴ | 10⁶ | 10⁸ | 10¹¹ |
|---|---|---|---|---|---|
| N = 8 | 0,098 | 0,066 | 0,043 | 0,031 | 0,057 (bei s = 0,03) |
| N = 12 | 0,096 | 0,063 | | | |

Alle Werte mit s = 0,1, außer dem letzten. Eine Verletzung fand diese Suche nie, der kleinste Wert ist +0,031. Der Abstand schrumpft nur langsam, etwa mit dem Logarithmus der Länge. **Deutung:** Damit S zur Stufe wird, müssen sich die Schutzdauern um einen Zeitpunkt der Periode häufen. Re P̂ ≥ 0 erlaubt das nur, wenn sich die Häufung über viele Größenordnungen von ζ verteilt.

**Höchstdauer.** Eine Schranke ζ ≤ L allein schließt den Mechanismus nicht aus. Nur L/τ zählt, und τ ist frei. Schneidet man das Beispiel sehr weit hinten ab und gleicht den kleinen Fehler mit etwas größerem δ aus, bleibt die Verletzung (überschlagen, nicht ausgeführt). Ein gesichertes Beispiel mit begrenztem ζ und Gewichten 1/n statt qⁿ/n steht in `../../pruefungen/pr-348.md`, Abschnitt 3 (vom Prüfer, noch nicht gegengelesen).

## 4. Zusatzbedingung: nur ein Gipfel

*Steigt p bis zu einer Stelle und fällt danach, ist für jede Periode τ |Στp((x+k)τ) − 1| ≤ τ·max p,* also |F(x) − x| ≤ τ·max p·min(x, 1−x). Das ist der übliche Vergleich von Summe und Integral. ∎ Perioden, die kurz gegen 1/max p sind, geben also immer fast gerade Sägezähne.

**Was das nicht sagt:** Hat ζ einen schmalen, hohen Gipfel und einen langen Auslauf, ist τ·max p bei Perioden von der Größe der Gipfelstelle nicht klein, und die Abschätzung ist leer. Dieser Fall ist hier weder durch die Abschätzung noch durch die Suche gedeckt. Eine Ergänzung dazu und eine Rechnung mit einem Gipfel bis 300 Perioden, ohne Verletzung, stehen in `../../pruefungen/pr-348.md`, Abschnitt 4 (vom Prüfer, noch nicht gegengelesen). (∗) ist auch damit für Verteilungen mit einem Gipfel **nicht bewiesen**.

**Suche** (Gleitkomma). Quotient = Psi/(ln⟨S⟩ − ⟨ln S⟩), negativ heißt Verletzung. Schutzkurve und Verlauf werden zugleich gewählt.

| Programm | Klasse | kleinster Quotient | Kontrolle: Bedingung um 0,05 gelockert |
|---|---|---|---|
| `one_pulse.py`, ein Stoß | ein Gipfel, ζ ≤ 2, 4 und 6 Perioden (24, 12 und 6 Zellen je Periode) | 0,675 / 0,700 / 0,725, kleinster bei Gipfel nahe τ/2 | verletzt |
| `one_pulse.py`, ein Stoß | alle, ζ ≤ 6 Perioden | 0,46 | verletzt |
| `many_pulses.py joint`, bis 24 Stöße | ein Gipfel, ζ ≤ 2 bis 4 Perioden | 0,63 (20 Läufe) | 8 von 8 verletzt |
| `many_pulses.py joint`, 16 Stöße | alle, ζ ≤ 2 Perioden | 0,57 (8 Läufe) | 8 von 8 verletzt |
| dasselbe, eine Störung in unendlich langer Periode | ein Gipfel / alle, ζ ≤ 2 Musterlängen | 0,48 / 0,45 (je 8 Läufe) | nicht gerechnet |

**Feste Schutzkurven** (`many_pulses.py fixed`, nur die Periode 3T, bis 192 Stöße, je sechs Starts). Der Quotient wird bei großen Störungen für jede Kurve klein, auch bei der Exponentialverteilung, wo (∗) ein Satz ist. Vergleichen muss man deshalb mit der ersten Zeile. Alle Kurven außer der letzten vor der Kontrolle liegen 3 bis 16 % darunter:

| ζ | 16 | 32 | 64 Stöße je T |
|---|---|---|---|
| **exponentiell (Satz)** | 0,709 | 0,549 | 0,448 |
| Gamma, Form 1,25 | 0,670 | 0,524 | 0,435 |
| Gamma, Form 1,5 | 0,640 | 0,504 | 0,433 |
| Gamma, Form 2 | 0,598 | 0,478 | 0,404 |
| SIRS, Raten 1 : 1,5 | 0,601 | 0,480 | 0,402 |
| SIRS, Raten 1 : 5 | 0,633 | 0,500 | 0,415 |
| P = max(1−t, 0) | 0,624 | 0,496 | 0,413 |
| P = (max(1−t,0) + e^{−t})/2 | 0,712 | 0,566 | 0,450 |
| Kontrolle: Gamma, Form 6, Re P̂ < 0 | verletzt | verletzt | verletzt |

Gleichheit wird nur bei konstantem S angenähert. Am ungünstigsten ist dieses Muster: lange konstant bei sehr kleinem S, eine Pause, ein großer Stoß, wieder konstant.

**Grenzen:** wenige Startwerte, lokale Suche, höchstens 64 Stützstellen je T. Der Mechanismus aus Abschnitt 2 läge außerhalb der Reichweite der Suche mit vielen Stößen. Dass sie ihn nicht findet, sagt also nur etwas für P mit einem Gipfel oder mit kurzem Auslauf.

## 5. Die Zwischenungleichung ⟨J ln S⟩ ≤ ⟨J⟩⟨ln S⟩

**Umformung.** Sei ℓ = p∗J die Rate, mit der Menschen wieder empfänglich werden. Aus S' = ℓ − J und ⟨S' f(S)⟩ = 0 folgt ⟨J⟩ = ⟨ℓ⟩ und ⟨J f(S)⟩ = ⟨ℓ f(S)⟩. Die Zwischenungleichung sagt also: ℓ und ln S sind nicht positiv korreliert. Und (∗) heißt ⟨ℓ/S⟩·exp⟨ln S⟩ ≥ ⟨ℓ⟩.

**Satz.** *Hat ζ eine Dichte p, stetig nahe 0 von rechts, und ist p(0+)·T < 1, dann ist die Zwischenungleichung für ein J verletzt.*

*Beweis.* Wähle S0 > 0 so klein, dass J0 = (1−S0)/T > p(0+). Beginne im konstanten Zustand (S0, J0).
1. *Pause:* J = 0 auf (0, G). Dann ist ℓ(t) = J0·P(t).
2. *Stoß* bei G, der S auf e^{−Λ} senkt. Seine Größe ist höchstens 1.
3. *Halten:* J = ℓ auf (G, G+ε), also S = e^{−Λ}. Dort ist ℓ ≤ J0·P(G) + sup_{(0,ε)}p·(1 + O(ε)). Für G mit kleinem P(G) > 0 und kleines ε ist das ≤ (1−c)J0 mit c > 0, gleichmäßig in Λ.
4. *Erholen:* J = 0, bis S = S0. Danach J = ℓ, also S = S0.

In einer sehr langen Periode ist ⟨J⟩⟨ln S⟩ − ⟨J ln S⟩ = ⟨(⟨J⟩−J)·ln(S/S0)⟩, und ⟨J⟩ → J0. Das Vorzeichen ist also das von I = ∫(1 − J/J0)·ln(S/S0)dt. Der Teil 3 trägt höchstens −cε(Λ + ln S0) bei. Die übrigen Teile bleiben für Λ → ∞ beschränkt: im Stoß ist ∫J ln S dt = ∫ln σ dσ, beim Erholen wächst S mit einer Rate ℓ ≥ J0·P(t), die anfangs von 0 weg beschränkt ist (ε so klein, dass P(G+2ε) > 0), und ab S = S0 ist der Beitrag null. Also I → −∞. Nach der Störung geht J gegen J0 (Erneuerungssatz), der Verlauf lässt sich deshalb mit langer Periode wiederholen. ∎

**Wen es trifft:** p(0+) = 0 bei jeder Gammaverteilung mit Form > 1 und bei jeder Summe zweier Exponentialzeiten, also beim gewöhnlichen SIRS. p(0+)T = 1/2 bei P = max(1−t, 0). Bei log-konvexem P ist p(0+)T ≥ 1, passend dazu, dass die Ungleichung dort ein Satz ist.

**Nachgerechnet** (`between.py`, Gleitkomma, S0 = 0,05, ε = 0,3). I < 0 heißt verletzt:

| P | p(0+)T | Λ = 10 | 100 | 300 |
|---|---|---|---|---|
| e^{−t} (Kontrolle, Satz) | 1 | +5,7 | +7,1 | +10,2 |
| max(1−t, 0) | 1/2 | +0,6 | −9,8 | −32,8 |
| Gamma, Form 2 | 0 | +0,7 | −11,3 | −37,8 |
| SIRS, Raten 1 : 5 | 0 | +1,8 | −7,9 | −29,2 |
| (max(1−t,0) + e^{−t})/2 | 3/4 | +6,0 | +2,1 | −6,7 |

Die frühere Suche (`../schutzverlauf-klasse/convex_attack.py`) fand das nicht, weil S dafür eine Zeit lang fast null bleiben muss. (∗) ist in diesen Verläufen nicht verletzt, weil ⟨J/S⟩ beim Halten wie e^{Λ} wächst.

## 6. Was das für einen Beweis heißt

1. (∗) für alle P mit Re P̂ ≥ 0 ist falsch. Vermutung A ist damit **nicht** widerlegt, aber der Weg dorthin über (∗) trägt nicht allgemein.
2. Ein Beweis muss mehr über P benutzen als Re P̂ ≥ 0. „Nur ein Gipfel“ ist einfach, trifft Gamma und SIRS und hielt in den Suchen aus Abschnitt 4 stand.
3. Er darf nicht über die Zwischenungleichung laufen, auch nicht für konvexe P.

## 7. Programme

`run_all.sh` erzeugt `results/` neu (vier Kerne, wenige Minuten). Gesichert sind nur `certify_arb.py` und `certify_steps.py`. In `common.py` steht, warum bei stückweise linearem P die Bedingung Re P̂ ≥ 0 für alle ω auf ein endliches Intervall zusammenfällt. Geprüft wird sie dort auf einem Raster.
