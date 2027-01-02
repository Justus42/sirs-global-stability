# Gemischte Schutzdauern und Krankheitstote: Einpendeln für jedes R0 und jede Mischung

1.1.2027, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis, von keinem Mathematiker gelesen. Zwei andere Sitzungen desselben KI-Modells haben die erste Fassung (sha256 `d6ec42d9…`) unabhängig gelesen (`../../pruefungen/schutzverlauf-mischungen-alle.md` und `../../pruefungen/schutzverlauf-mischungen-alle-lesung-a.md`): Beide sagen, der Beweis trägt. Ihre Hinweise betreffen den Wortlaut und sind eingearbeitet. Seitdem neu ist Folgerung 3 im Netz samt Beweis. Diesen Teil hat nur eine der beiden Sitzungen gelesen und nachgerechnet (erster Bericht, Abschnitt 5: trägt). Für einen Teil gibt es einen Lean-Beweis, sein Status steht dort (Abschnitt 7). Der Text beweist Vermutung 8 aus [V] und ersetzt die Zusatzannahmen in [M] (R0 ≤ 3 mit (Λ)) und [E] (R0 ≤ 10 mit (Λ')). Neuheit wird nicht behauptet.
[Q] = `../schutzverlauf-klasse/SATZ.md`, [C] = `../schutzverlauf-sirs/SATZ.md`, [V] = `../schutzverlauf-verstaerkung/SATZ.md`, [K] = `../schutzkurven-logkonvex/SATZ.md`, [M] = `../schutzverlauf-mischungen/SATZ.md`, [E] = `../schutzverlauf-mischungen/ERWEITERUNG.md`.

## 1. Aussage

Modell wie in [Q] 1: ζ ist die Zeit von der Ansteckung bis zur Rückkehr der Empfänglichkeit, P(t) = P(ζ > t), T = E ζ, S = 1 − P∗J, J = S·F.

**Klasse.** ζ = I + D, I exponentiell mit Mittel 1 (das legt die Zeiteinheit fest). Unabhängig davon wird eine Rate γ ∈ (0, ∞] nach einer Verteilung π gezogen, und D ist exponentiell mit Rate γ (γ = ∞ heißt D = 0). Einzige Voraussetzung: **T = 1 + θ < ∞ mit θ = ∫dπ/γ.** Endlich und unendlich viele Raten sind erlaubt, auch beliebig nahe bei 0.

> **Satz 1 (die Ungleichung).** *Sei J messbar auf ganz ℝ, 0 < c0 ≤ J ≤ C, c0 ≤ S = 1 − P∗J, und ζ aus der Klasse. ⟨·⟩ sei der Mittelwert über eine Periode, falls J periodisch ist, oder der Erwartungswert unter einem invarianten Maß auf einer Menge solcher Verläufe wie in [Q] 3. Dann gilt*
> ```
> (∗)     ⟨J/S⟩ · e^{⟨ln S⟩} ≥ ⟨J⟩ ,     mit Gleichheit nur für konstantes S und J.
> ```

> **Satz 2 (Einpendeln).** *Die Schutzdauer sei aus der Klasse, im Netz in jeder Stadt mit eigener Rate der ansteckenden Zeit und eigener Verteilung π_i. Der Verlauf der Ansteckungskraft sei zulässig und von beschränkter Variation wie in [Q], im Netz sei die Matrix irreduzibel. Dann läuft für **jeden** solchen Verlauf und **jedes** R0 > 1 jeder Start mit Infektion (wie in [Q] 4, „Start“) ins Gleichgewicht. Dasselbe gilt mit Sättigung J = S·g(F) unter den Voraussetzungen 2 bis 6 aus [V] Abschnitt 3. An die Stelle der Voraussetzung 1 dort treten (∗) und Re P̂ ≥ 0 (Abschnitt 6).*

> **Folgerung 3 (Geburten, Todesfälle, lebenslanger Schutz, Krankheitstote).** *Im Modell aus [M] Folgerung 3 (konstanter Zustrom, natürliche Sterberate μ > 0, Ansteckung nach Anzahl) gilt das Einpendeln für jedes R0 > 1, gleich wie klein der Anteil der Krankheitstoten oder der lebenslang Geschützten ist. Ohne natürliche Todesfälle (μ = 0) sind beide nicht erlaubt, weil T dann unendlich ist. Es gilt auch im Netz, wenn jede Stadt ihren eigenen konstanten Zustrom, ihre eigenen Raten und Anteile hat, niemand umzieht und im Übrigen die Voraussetzungen 1, 3, 4 und 5 aus [C] Abschnitt 6 gelten (die Sterberate aus 1 ist hier die natürliche).*

Was nicht erfasst ist: Schutz, der in einer Gruppe nicht exponentiell endet (bei D gammaverteilt mit Form über 1 gibt es Dauerwellen, [V] Folgerung 4), Ansteckung nach Anteilen der Lebenden, ein Zustrom, der von der Zahl der Lebenden abhängt, und allmählich nachlassender Schutz.

## 2. Größen

Setze

```
y = e^{−·}∗J              (die Zahl derer in der ansteckenden Zeit),     y' = J − y ,
u_γ(t) = γ∫_0^∞ e^{−γa} y(t−a) da ,  u_∞ = y ,     u_γ' = γ(y − u_γ) ,
r = ∫u_γ dπ               (der Rückfluss zu den Empfänglichen) ,
Z = ∫(u_γ/γ) dπ = Q∗y     (die Geschützten) ,     Q(t) = ∫_{γ<∞} e^{−γt} dπ ,   ∫Q = θ ,
B = S + y = 1 − Z .                                                                                  (1)
```

Es ist Z' = y − r und S' = r − J. y, u_γ, r und S liegen zwischen festen positiven Schranken, B auch, und Z ≤ 1. Weiter ⟨J⟩ = ⟨y⟩ = ⟨r⟩ und ⟨Z⟩ = θ⟨y⟩.

Sei ρ = ⟨J⟩/⟨J/S⟩. Wegen J = S·(J/S) und S ≤ 1 − c0T < 1 ist 0 < ρ < 1. Die Werte im zugehörigen Gleichgewicht sind

```
y* = (1−ρ)/T ,     Z* = θy* ,     b = ρ + y* = 1 − Z* .
```

Zu zeigen ist ⟨ln(S/ρ)⟩ ≥ 0, das ist (∗).

## 3. Vier Mittelwerte

**(a)** (S − ρ ln S)' = (1 − ρ/S)(r − J) hat Mittelwert 0, und ⟨(1 − ρ/S)J⟩ = ⟨J⟩ − ρ⟨J/S⟩ = 0. Also ⟨r/S⟩ = ⟨r⟩/ρ.

**(b)** (ln B)' = −Z'/B = (r − y)/B hat Mittelwert 0. Also ⟨r/B⟩ = ⟨y/B⟩.

**(c)** Für jede Rate ist **⟨y/r⟩ ≤ 1**:

```
⟨y/r⟩ ≤ ∫⟨y/u_γ⟩ dπ = 1 .                                                                            (2)
```

*Denn* 1/r ≤ ∫(1/u_γ)dπ (Jensen für 1/x), und für γ < ∞ ist (ln u_γ)' = γ(y/u_γ − 1) mit Mittelwert 0, also ⟨y/u_γ⟩ = 1. Für γ = ∞ ist y/u_γ = 1. Vertauschen darf man nach Fubini, weil y/u_γ gleichmäßig in γ beschränkt ist.

**(d)** Ist θ > 0, dann gilt

```
⟨Z/B⟩ ≤ θ⟨y/B⟩ .                                                                                     (3)
```

*Denn* Q ist als Mischung fallender Exponentialfunktionen log-konvex (Hölder), nicht wachsend und integrierbar, 0 < Q(0+) ≤ 1. Nach dem Lemma von Mao und Tian ([K] 2, dort auch der Fall Q(0+) < 1) ist also, wie in [Q] (4),

```
y = Z/θ + Z'/Q(0+) + ∫_0^∞ (Z(t) − Z(t−a)) m(da) ,     m ≥ 0 , ∫min(1,a) m(da) < ∞ .
```

Φ(x) = −ln(1−x) ist konvex mit Φ'(Z) = 1/B. Also ist (1/B(t))·(Z(t) − Z(t−a)) ≥ Φ(Z(t)) − Φ(Z(t−a)), rechts mit Mittelwert 0 für jedes a, und ⟨Z'/B⟩ = ⟨Φ(Z)'⟩ = 0. Beide Seiten sind höchstens const·min(1,a), weil Z beschränkt und Lipschitz-stetig und B ≥ c0 ist, also darf man ⟨·⟩ und ∫m(da) vertauschen. Das gibt (3). ∎

## 4. Die Ungleichung zu jedem Zeitpunkt

> **Lemma.** *Für alle S, y, r > 0 und Z = 1 − S − y > 0 ist*
> ```
> 𝓡 := ln(S/ρ) + ρry/(y*SB) + y*y/(br) − y/B − y*/b + (b/B − 1)·Z/Z*  ≥ 0 ,                           (4)
> ```
> *mit Gleichheit nur für S = ρ, y = y*, r = y*. Für θ = 0 (dann Z = 0, B = b = 1) entfällt der letzte Summand, und es gilt dasselbe.*

*Beweis.* Drei Schritte.

- *Arithmetisches und geometrisches Mittel:* Der zweite und dritte Summand sind zusammen mindestens 2y·√(ρ/(bSB)).
- *Letzter Summand:* Er ist mindestens b/B − 1. Denn für B ≤ b ist Z ≥ Z*, und für B ≥ b ist b/B − 1 ≤ 0 und Z ≤ Z*. Und b/B − 1 ≥ ln(b/B).
- Setze t = √(S/B) und τ = √(ρ/b), beide in (0, 1). Wegen y = B − S ist y/B = 1 − t², y/√(SB) = 1/t − t, und y*/b = 1 − τ². Außerdem ist ln(S/ρ) + ln(b/B) = 2 ln(t/τ). Also

```
𝓡 ≥ g(t) := 2 ln(t/τ) + t² + τ² − 2 + 2τ(1/t − t) ,
g'(t) = 2/t + 2t − 2τ/t² − 2τ = 2(1 + t²)(t − τ)/t² ,     g(τ) = 2τ² − 2 + 2 − 2τ² = 0 .              (5)
```

g hat also bei t = τ sein einziges Minimum, und das ist 0. *Gleichheit:* Dann ist b = B und t = τ, also S = ρ und y = y*, und im ersten Schritt muss ρry/(y*SB) = y*y/(br) sein, also r = y*. ∎

## 5. Beweis von Satz 1

Mittle (4). Wegen y = B − S ist y/(SB) = 1/S − 1/B, mit (a) und (b) also

```
⟨ρry/(y*SB)⟩ = (ρ/y*)(⟨r/S⟩ − ⟨r/B⟩) = ⟨r⟩/y* − (ρ/y*)⟨y/B⟩ .
```

Mit (2) ist ⟨y*y/(br)⟩ ≤ y*/b. Weiter ist ⟨(b/B − 1)Z/Z*⟩ = (b/Z*)⟨Z/B⟩ − ⟨Z⟩/Z*, und wegen ⟨Z⟩ = θ⟨r⟩ und Z* = θy* hebt sich ⟨Z⟩/Z* gegen ⟨r⟩/y* weg. Mit ρ + y* = b bleibt genau

```
⟨ln(S/ρ)⟩ = ⟨𝓡⟩ + (y*/b)·(1 − ⟨y/r⟩) + (b/y*)·(⟨y/B⟩ − ⟨Z/B⟩/θ) .                                     (6)
```

Alle drei Teile sind ≥ 0, nach (4), (2) und (3). Also ⟨ln S⟩ ≥ ln ρ, das ist (∗). Für θ = 0 entfällt der letzte Teil, und in der Rechnung ist B = 1, r = y und ⟨r⟩/y* − (ρ/y*)⟨y⟩ − ⟨y⟩ = 0, weil ρ + y* = 1 ist.

*Gleichheit:* Dann ist ⟨𝓡⟩ = 0, nach dem Lemma also y = y* und S = ρ fast überall, wegen der Stetigkeit überall. Aus y' = J − y folgt J = y* fast überall. ∎

## 6. Beweis von Satz 2 und Folgerung 3

**Satz 2.** (∗) ist die einzige Stelle, an der [Q] Abschnitt 5 die besondere Form der Schutzkurve benutzt, für eine Stadt und für das Netz (so auch [C] Folgerung 2). (∗) hängt nicht von der Zeiteinheit ab, jede Stadt darf also ihre eigene haben. Auf den Grenzverläufen sind J und S durch positive Konstanten nach unten beschränkt ([Q] 4). Der letzte Schritt in [Q] 5 braucht nur Re P̂_i(iω) ≥ 0 ([Q] Satz 4). Das gilt hier: Für jede Rate ist Re P̂_γ(iω) = (1 + 1/γ)/((1+ω²)(1+ω²/γ²)) > 0 (für γ = ∞: 1/(1+ω²)), und P̂ ist das Mittel über π. Mit Sättigung benutzt [V] Satz 7 die Voraussetzung an P_i auch nur für (∗) und für Re P̂_i ≥ 0. ∎

**Folgerung 3, eine Bevölkerung.** In [M] Folgerung 3 steht die Zurückführung auf die Klasse: Die ansteckende Zeit endet mit Rate c + μ, danach ist D exponentiell mit Rate γ_k + μ, für lebenslang Geschützte und Krankheitstote mit Rate μ, und für den Rest ist D = 0. Alle Raten sind mindestens μ, also θ < ∞. (Λ) wurde dort nur für Satz 1 gebraucht. ∎

**Folgerung 3, Netz.** Die Rechnung in [M] gilt in jeder Stadt für sich, denn sie benutzt von der Ansteckung nur die Zahl J_i der Neuansteckungen. Zählt man den Fehlbestand M_i durch Krankheitstote mit, dann ist W_i = S_i + y_i + Σ_k z_{k,i} + M_i eine Größe mit W_i' = μ_i − μ_iW_i. Also ist S_i = 1 − P_i∗J_i bis auf Anfangsterme, die wie e^{−μ_it} abklingen. Auf den Grenzverläufen gilt das genau, und dort wird gerechnet. Die übrigen Schritte aus [C] Abschnitt 6 gehen je Stadt wie dort:

- *(iii):* λ̄_ij(a) ≤ const·P_j(a), und P_j klingt exponentiell ab, weil alle Raten mindestens μ_j sind und die ansteckende Zeit mit Rate c_j + μ_j endet. Mit M_j(0) = 0 ist S_j ≤ W_j ≤ max(N_j(0), 1) und für die Ansteckungen ab der Zeit 0 auch P_j∗J_j ≤ W_j.
- *(iv):* S_i' ≥ μ_i − (μ_i + F_i)S_i gilt weiter, der Zustrom ist ja konstant.
- Danach wie Satz 2, mit (∗) für jedes P_i. ∎

## 7. Bemerkungen

- **Das gewöhnliche SIRS** ist der Fall einer einzigen Rate. Dann sind (2) und (3) Gleichungen, und der Beweis ist kürzer als der in [C], der dafür auch gammaverteilte ganze Schutzdauern ζ mit Form bis 2 erfasst (in Abschnitt 1 geht es dagegen um die Form von D, der Zeit nach der ansteckenden Phase). Beide Klassen enthalten einander nicht.
- **Warum es jetzt ohne (Λ) geht.** [M] und [E] benutzen je Gruppe eine eigene Hilfsgröße aus u_γ. Hier sind es nur drei, und sie hängen vom Rückfluss r und von den Geschützten Z insgesamt ab: 1 − 1/r mit (2), 1/B mit (3) und 1/B mit (b). Der Faktor 1/B fängt den Fall auf, an dem [M] scheiterte (fast alle lange geschützt, S winzig).
- **Was von Thieme und van den Driessche 1999 trägt.** Ihr Weg (Re P̂ ≥ 0 und Cauchy-Schwarz) gibt bei beliebigem Verlauf der Ansteckungskraft nur ⟨J/S⟩⟨S⟩ ≥ ⟨J⟩, und das ist schwächer als (∗) ([Q] 6). Er reicht nur bei konstanter Ansteckungskraft, wo ⟨S⟩ = 1/R0 von selbst gilt.
- **Passt zum Gegenbeispiel** in [V] Abschnitt 4 (nie steigendes Risiko, aber keine Mischung): Dort gilt (3), aber (2) ist verletzt.
- **Lean:** Die Fassung für eine Bevölkerung und endlich viele Raten, mit Geburten, Todesfällen, lebenslangem Schutz und Krankheitstoten, steht in `../schutzverlauf-mischungen-alle-lean/BEWEIS.md`. Das Netz, unendlich viele Raten, die Sättigung und Satz 1 selbst sind nur hier bewiesen. Für endlich viele Raten geht (3) auch ohne das Lemma von Mao und Tian, über die Partialbruchzerlegung von 1/Q̂ (Hinweis aus der zweiten Gegenlese).

## 8. Rechnungen (`check.py`, Gleitkomma, `results/check.txt`, nur Hinweis)

| Was | Ergebnis |
|---|---|
| (4) und (5) an Zufallspunkten | nie negativ. Mit falschem y* wird (4) negativ |
| 4 000 zufällige periodische Verläufe, Mischungen aus bis zu vier Raten zwischen 10⁻⁴ und 10³, 1/ρ bis etwa 9 000 | ⟨ln(S/ρ)⟩, (2), (3) und (4) ohne Verletzung, (6) stimmt |
| Kontrollen: D gammaverteilt mit Form 1,5 und 3, fallendes Risiko aus [V] | (2) ist verletzt, bei Form 3 auch (∗) |

## 9. Schwache Stellen

1. (3) stützt sich auf das Lemma von Mao und Tian, auch bei Q(0+) < 1 und bei Raten nahe 0.
2. (2) und (b): Die Mittelwerte sind null, weil ln u_γ und ln B beschränkt sind. Das braucht J ≥ c0 > 0 und S ≥ c0.
3. (6): das Wegheben von ⟨r⟩/y* und ⟨Z⟩/Z*.
4. Satz 2 stützt sich ganz auf [Q] 4 bis 6 und [V] Satz 7, Folgerung 3 auf [M] Folgerung 3.
