# Beweisweg: eine Ljapunow-Funktion für das gewöhnliche SIRS mit beliebigem Ansteckungsverlauf

Stand 27.12.2026, Claude Opus 5.6 (KI). Status **geprüft**: Eine andere Sitzung hat die Abschnitte 1 bis 5 von Hand nachvollzogen und mit Lean verglichen (`pruefungen/pr-371.md`). In Lean ausgeführt in `lean/SIRS/InfectionAge/` (Zuordnung am Ende). Aussage: `AUSSAGE.md`. Neuheit wird nicht behauptet.

Der Handbeweis (`../schutzverlauf-sirs/SATZ.md`) braucht Mittelwerte unter invarianten Maßen, eine nur abstrakt gewählte Funktion Q und am Ende einen Satz von Paley und Wiener. Für das gewöhnliche SIRS geht es ohne das. Q lässt sich hinschreiben, und aus den Ungleichungen wird eine Funktion, die entlang jedes Verlaufs bis auf abklingende Störungen fällt. Dauerhaftigkeit der Infektion und Einpendeln folgen beide daraus. Funktionen der Form x − x* ln x mit einem Speicherterm für die vergangenen Ansteckungen sind in diesem Gebiet üblich (aus dem Gedächtnis, nicht nachgeschlagen). Die Bauart ist also nicht eigen.

## 1. Bezeichnungen

S = 1−y−z, J = S·F, k(a) = e^{−ma}lam(a) für a ≥ 0, R0 = ∫k > 1, g = k/R0, G(u) = ∫_u^∞ g, also G(0) = 1.
ρ = 1/R0, T = (c+d+m)/((c+m)(d+m)), J* = (1−ρ)/T, z* = c(1−ρ)/(c+d+m), K = d(1−ρ)/(c+d+m), h(x) = x − J* ln x, N = F/R0.

Wegen y = 1−S−z gilt fast überall

```
S' = m(1−S) + dz − J ,      z' = c(1−S) − (c+d+m)z .                                                   (1)
```

Nachgerechnet: 1/T = m + cd/(c+d+m). Und z* passt zu `endemicZ`, denn z* = cJ*/((c+m)(d+m)).

## 2. Die Zahlenungleichung

> **Lemma A.** *Für 0 < ρ < 1, 0 < S ≤ 1, f > 0 und a = 1−ρ ist*
> ```
> f(1 − ρ/S) ≤ a·ln(S/ρ) + a(f−a)(f−(1−S))/f ,                                                        (2)
> ```
> *mit Gleichheit nur für S = ρ und f = a.*

Das ist Lemma 1 des Handbeweises mit x = 1−f und Q(x) = a(1 − a/(1−x)).

*Beweis.* Sei v = √(ρ/S), e = 1−S ≥ 0. Aus ln v ≤ v−1 folgt

```
a + e − ln(S/ρ) = 2 − Sv² − S + 2 ln v ≤ 2ev − S(v−1)² .                                               (3)
```

f mal (rechte minus linke Seite von (2)) ist a f ln(S/ρ) + a(f−a)(f−e) − f²(1−ρ/S) = e v² f² − a f (a + e − ln(S/ρ)) + a²e, denn a − 1 + ρ/S = ρ(1−S)/S = e v². Mit (3) ist das

```
≥ e(vf − a)² + a f S(v−1)² ≥ 0 .
```

Gleichheit verlangt v = 1, also S = ρ und e = a > 0, und dann f = a. ∎

## 3. Der Zustandsteil

> **Lemma B.** *Sei U = S − ρ ln S + K(z − z* ln z). Solange S, z > 0 sind, gilt fast überall*
> ```
> U' = J* ln(S/ρ) − J + ρF − D(S,z) ,                                                                 (4)
> ```
> *mit einem auf 0 < S ≤ 1, z > 0 stetigen D ≥ 0, das nur für S = ρ, z = z* verschwindet.*

*Beweis.* (4) ist die Definition von D:
D = J* ln(S/ρ) − (m(1−S) + dz)(1−ρ/S) − K(1−z*/z)(c(1−S) − (c+d+m)z). Sie zerfällt in zwei Teile.
- *m-Teil:* m[ a ln(S/ρ) − (1−S)(1−ρ/S) ] ≥ 0, denn (1−S)(1−ρ/S) = a(1−ρ/S) − (S−ρ)²/S und 1−ρ/S ≤ ln(S/ρ).
- *d-Teil:* cd/(c+d+m) mal (rechte minus linke Seite von (2)) mit f = (c+d+m)z/c. Dann ist z*/z = a/f. ∎

## 4. Der Ansteckungsteil

Sei t₁ so, dass F, S, z > 0 auf [t₁, ∞) sind (Abschnitt 5). Wegen S/ρ = J/N ist J* ln(S/ρ) − J + ρF = −h(J) + h(N).

*Jensen als Tangente.* Es ist ln J(s) ≤ ln N(t) + J(s)/N(t) − 1. Multipliziert mit g(t−s) und über [t₁, t] integriert, mit μ(t) = ∫_0^{t−t₁} g ≤ 1 und ∫_{t₁}^t g(t−s)J(s)ds ≤ N(t):

```
∫_{t₁}^t g(t−s) ln J(s) ds ≤ ln N(t) + (1−μ(t))(1 − ln N(t)) .                                          (5)
```

Mit e(t) = N(t) − ∫_{t₁}^t g(t−s)J(s)ds ≥ 0 (Beiträge aus der Zeit vor t₁) heißt das

```
h(N(t)) ≤ ∫_{t₁}^t g(t−s)h(J(s))ds + r(t) ,     r = e + J*(1−μ)(1+|ln N|) .                              (6)
```

*Speicher.* Vertauschen der Integrale gibt ∫_{t₁}^t ( h(J(s)) − ∫_{t₁}^s g(s−q)h(J(q))dq ) ds = W(t) := ∫_{t₁}^t G(t−q)h(J(q))dq. Also

```
U(t) + W(t) + ∫_{t₁}^t D ds ≤ U(t₁) + ∫_{t₁}^t r ds .                                                   (7)
```

h ist nach unten beschränkt und ∫G < ∞ (Abschnitt 5 (i)), also ist W nach unten beschränkt. U ≥ 0, weil 0 < S, z ≤ 1. Ist r integrierbar, folgt aus (7):

- U ist beschränkt. Also bleiben S und z über einer positiven Konstante.
- ∫_{t₁}^∞ D ds < ∞.

S und z sind Lipschitz-stetig, D ist auf dem kompakten Wertebereich stetig und ≥ 0. Bliebe (S,z) zu beliebig großen Zeiten von (ρ, z*) entfernt, dann jedes Mal eine feste Zeit lang, und das Integral wäre unendlich. **Also (S,z) → (ρ, z*)**, und y → 1−ρ−z* = J*/(c+m).

*Ansteckungskraft.* Sei A(t) = ∫_0^t k(t−s)J(s)ds = F − F₀. A ist gleichmäßig stetig, weil k integrierbar und J beschränkt ist. Aus y' = SA + SF₀ − (c+m)y, F₀ → 0 und der Konvergenz von S und y folgt: Die Mittel von SA über kurze Zeitstücke gehen gegen J*, wegen der gleichmäßigen Stetigkeit also SA selbst. Damit A → J*/ρ und F → J*R0 = (R0−1)/T. ∎

## 5. Was dafür noch gebraucht wird

**(i) k(a) ≤ Ce^{−κa}** mit κ = min(c,d)/2, weil `stillProtected a` ≤ (1+ca)e^{−min(c,d)a}. Also klingen k, G und 1−μ exponentiell ab.

**(ii) F ist beschränkt.** Aus J = y' + (c+m)y und 0 ≤ y ≤ 1 folgt ∫_0^t e^{−κ(t−s)}J(s)ds ≤ 1 + (c+m)/κ. Sei M eine obere Schranke von F.

**(iii) S hat auf [τ, ∞) eine positive untere Schranke, für jedes τ > 0.** (S+z)' = (c+m)y − J ≥ c − (c+M)(S+z). Also ist S+z ≥ β > 0 ab τ/2. S' ≥ dz − MS = d(S+z) − (d+M)S ≥ dβ − (d+M)S gibt die Schranke für S ab τ.

**(iv) Ab einer Zeit t₁ ist F > 0, und −ln F(t) ≤ C₁ + C₂t.** Mehr Dauerhaftigkeit wird vorab nicht gebraucht.
- F₀ ist nicht fast überall 0 und S > 0 für t > 0, also J > 0 auf einer Menge mit positivem Maß. A = k∗J ist stetig und hat positives Integral, ist also auf einem Intervall ≥ α > 0, das in (τ, ∞) liegt für ein τ > 0.
- Sei B = A·1_{[τ,∞)}. Mit S ≥ s₀ auf [τ, ∞) ist B ≥ s₀ k∗B, also B ≥ s₀² (k∗k)∗B. k∗k ist stetig und nicht 0, also ≥ η > 0 auf einem Intervall. Deshalb folgt aus B ≥ α auf einem Intervall der Länge l: B ≥ qα auf einem um eine feste Strecke verschobenen und um eine feste Strecke längeren. Nach endlich vielen Schritten überlappen sich die Intervalle und decken eine Halbachse. Die Schranke fällt dabei höchstens geometrisch.
- Dass lam auf einem Intervall positiv ist, wird nicht verlangt.

**(v) r ist integrierbar:** e(t) ≤ F₀(t)/R0 + const·e^{−κ(t−t₁)}. Und (1−μ)(1+|ln N|) ist höchstens e^{−κ(t−t₁)} mal eine lineare Funktion von t. z > 0 ab t₁ folgt aus F > 0 (t₁ etwas später wählen).

**(vi) Genau ein Verlauf.** Aus J folgen y und z ausdrücklich, die Gleichung für J ist eine Volterra-Gleichung mit beschränkten Kernen. Mit abgeschnittenen Werten (S durch max(S,0), F durch min(F,M)) hat sie genau eine Lösung. Diese hat S ≥ 0 und nach (ii) F ≤ M, das Abschneiden ändert also nichts.

## 6. Rechnung

Probe in Gleitkomma, nicht abgelegt, Hinweis und kein Beleg: (2) an 4 Millionen zufälligen Punkten nie verletzt, (4) mit D ≥ 0 an drei Verläufen mit Latenz und schmaler Ansteckungszeit bis auf den Diskretisierungsfehler bestätigt.

## 7. Netz

Lemma B gilt für jeden Zustrom F, auch in einem Netz mit eigenen Raten je Stadt. Ausgeführt ist das in `../schutzverlauf-sirs-netz-lean/BEWEIS.md`, dessen Status steht dort.

## 8. Zuordnung zu den Lean-Dateien

| Abschnitt | Datei | Sätze |
| --- | --- | --- |
| 2, 3 (D) | `Inequality.lean` | `gap_nonneg` (Lemma A), `loss_nonneg`, `eq_of_loss_eq_zero` |
| 3 (U) | `Energy.lean` | `energy_deriv` (Lemma B), `exists_lower_bound` |
| 4 | `Core.lean`, `Settle.lean` | `state_tendsto`, `tendsto_of_integral_bounded` |
| 4, letzter Absatz | `Convolution.lean`, `Convergence.lean` | `uniformContinuous_conv`, `Regular.force` |
| 5 (i) | `Kernel.lean` | `Params.Valid.exists_decay` |
| 5 (ii) | `Existence.lean` | `force_bound` |
| 5 (iii) | `Convergence.lean` | `Regular.exists_S_lower` |
| 5 (iv) | `Spread.lean`, `Convergence.lean` | `spread`, `Regular.exists_pos` |
| 5 (v) | `Convergence.lean` | `Regular.state` |
| 5 (vi) | `Volterra.lean`, `Existence.lean` | `exists_volterra`, `exists_regular`, `IsCourse.eqOn` |

Kleine Abweichungen: In Lean wird z*, K und J* nicht mit `endemicZ` und `endemicRate` bezeichnet, sondern ausgeschrieben, `settling` rechnet am Ende um. Der Grenzwert von F wird über ρA statt SA geführt.
