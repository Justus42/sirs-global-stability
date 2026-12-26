# Voraussetzungen der Vermutung von Forien, Pang, Pardoux, Zotsa-Ngoufack: Beweise

26.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweise, kein Lean, von einer anderen Sitzung desselben KI-Modells gegengelesen (`../../pruefungen/pr-329.md`), von keinem Mathematiker. Ergebnis und Literatur stehen in `BERICHT.md`.

Quelle: [arXiv 2210.04667v2](https://arxiv.org/abs/2210.04667v2), TeX-Quelltext. Nummern nach dieser Fassung, in der Zeitschriftenfassung (Ann. Appl. Probab. 35(3), 2175–2216) sind Nummern und Voraussetzungen dieselben.

## 0. Bezeichnungen

λ(t) ≥ 0 ist die zufällige Ansteckungskraft, γ(t) ∈ [0, 1] die zufällige Empfänglichkeit zur Zeit t nach der Infektion, λ ≤ λ\*. η = sup{λ > 0}, γ\* = lim γ(t). λ̄ = E λ, R0 = ∫ λ̄, p = λ̄/R0. λ₀, γ₀ sind dieselben Größen für die Zeit ab 0. S ist die mittlere Empfänglichkeit, F die Ansteckungskraft, n = S·F die Neuinfektionen:

```
S(t) = E[γ₀(t) exp(−∫₀ᵗ γ₀F)] + ∫₀ᵗ E[γ(t−s) exp(−∫ₛᵗ γ(r−s)F(r)dr)] n(s) ds
F(t) = I(0) λ̄₀(t) + ∫₀ᵗ λ̄(t−s) n(s) ds
1    = E[exp(−∫₀ᵗ γ₀F)] + ∫₀ᵗ E[exp(−∫ₛᵗ γ(r−s)F(r)dr)] n(s) ds                      (3.6)
```

Voraussetzungen der Arbeit: **2.1(ii)** sup{λ > 0} ≤ inf{γ > 0}, ebenso für λ₀, γ₀. **4.1** E η < ∞, γ nichtfallend, am Anfang ist jeder entweder ganz empfänglich (γ₀ = 1) oder infiziert mit Infektionsalter ξ ≤ η. **4.2** γ ≥ γ\*/2 ab einer Zeit t\* mit E t\* < ∞. **4.3** γ\* deterministisch und positiv, und zu jedem δ gibt es ein *deterministisches* t_δ mit γ₀(t_δ) ∧ γ(t_δ) ≥ (1−δ)γ\* fast sicher. **4.4** Es gibt h > 0 fallend, h(0) = 1, mit λ̄(s+t) ≥ h(s) λ̄(t) für alle s, t, ebenso für λ̄₀; λ̄₀ stetig, λ̄ von beschränkter Variation. Dazu R0 > E[1/γ\*] und F(0) > 0.

## 1. Satz 1: Wörtlich ist die Vermutung leer

**Aus 2.1(ii), 4.3 und 4.4 folgt R0 = 0.** Also gibt es kein Modell mit R0 > E[1/γ\*] ≥ 1, das alle Voraussetzungen erfüllt.

*Beweis.* Nimm δ = 1/2. Fast sicher ist γ(t_δ) ≥ γ\*/2 > 0, also inf{γ > 0} ≤ t_δ, nach 2.1(ii) also λ(t) = 0 für t > t_δ. Damit ist λ̄(t) = 0 für t > t_δ. Wäre λ̄(t₀) > 0 für ein t₀, dann nach 4.4 λ̄(t₀ + t_δ + 1) ≥ h(t_δ + 1) λ̄(t₀) > 0, Widerspruch. ∎

Betroffen sind Conjecture 4.1, Conjecture 4.2 und Theorem 4.2(ii). Conjecture 4.2 nennt 2.1 nicht noch einmal. Die Arbeit setzt es in Abschnitt 2 aber allgemein voraus, und ohne 2.1(ii) gelten nach Remark 3.2 andere Gleichungen. Theorem 4.1 und 4.2(i) brauchen 4.3 und 4.4 nicht.

**Falls „positive“ bei h nur h ≥ 0 heißen soll:** Bei beschränkter Ansteckungsdauer erzwingt 4.4 dann h(s) = 0 für alle s > 0 (t nahe an sup{λ̄ > 0} einsetzen) und sagt nichts mehr. Die Vermutung ist dann nicht leer, aber falsch, und Theorem 4.2(ii) auch: λ = 2·1_[0,1), γ = 1_[6,∞), ξ gleichverteilt auf [0, 1], I(0) = 1. Dann ist λ̄₀(t) = 2(1−t)⁺ stetig, F(0) = 2, R0 = 2. Bis t = 5 ist niemand empfänglich, also n = 0 und F(t) = 0 für t ∈ [1, 5]. Damit ist F(t) = 0 für alle t ≥ 1. (Der Beweis in der Arbeit benutzt auch h(s₁+s₂) > 0.)

## 2. Zwei Korrekturen

**4.3′.** γ\* ist deterministisch und positiv, und zu jedem δ ∈ (0, 1) gibt es eine *zufällige* Zeit t_δ mit **E t_δ < ∞** und γ(t) ≥ (1−δ)γ\* für t ≥ t_δ fast sicher.

4.2 ist der Fall δ = 1/2. Für γ₀ folgt dasselbe, weil γ₀ = 1 oder γ₀(t) = γ(t+ξ).

- **K1 (kleinste Änderung):** 4.3 durch 4.3′ ersetzen, sonst nichts.
- **K2 (weiter, erlaubt auch beschränkte Ansteckungsdauern):** 4.3 durch 4.3′ ersetzen, die Bedingung mit h streichen, dafür S(0) > 0 verlangen. Das gilt zum Beispiel immer für I(0) < 1.

K1 ist nicht leer: λ = β·1_[0,η), γ = 1_[η+θ,∞), η exponentiell, θ ≥ 0 unabhängig mit E θ < ∞. Hier ist h(s) = e^(−s/Eη). Das ist das übliche SIRS-Modell, das 4.3 wörtlich ausschließt. Beschränkte Ansteckungsdauern schließt K1 wegen 4.4 aus, K2 erlaubt sie. K1 ist kein Spezialfall von K2: I(0) = 1 ist nur in K1 erlaubt.

Warum γ\* deterministisch bleibt: Ist γ\* zufällig, hängt S bei kleinem F davon ab, wer schon wie oft infiziert war. Ob die Infektion dann bleibt, ist hier nicht untersucht.

## 3. Satz 2: Unter K1 bleibt Theorem 4.2(ii) richtig

**Unter 2.1, 4.1, 4.3′, 4.4, R0 > 1/γ\* und F(0) > 0 gibt es c > 0 mit F(t) ≥ c für alle t.**

*Beweis.* Der Beweis der Arbeit benutzt das deterministische t_δ nur an einer Stelle, bei der Schranke S(t) ≥ (1−δ)γ\* exp(−∫_{t₁}ᵗ F) für t ≥ t₁+s₁. Sei

```
φ_δ(L) = P(t_δ > L) + λ* ∫_L^∞ P(t_δ > u) du.   Wegen E t_δ < ∞ geht φ_δ(L) → 0 für L → ∞.
```

Für t ≥ t₁+s₁ lässt man in S(t) die nach t₁ Infizierten weg und benutzt γ ≤ 1 auf [t₁, t]:

```
S(t) ≥ exp(−∫_{t₁}ᵗF) · { E[γ₀(t) e^(−∫₀^{t₁}γ₀F)] + ∫₀^{t₁} E[γ(t−s) e^(−∫ₛ^{t₁}γF)] n(s) ds }.
```

Es ist γ(t−s) ≥ (1−δ)γ\*(1 − 1{t_δ > t−s}) und n ≤ λ\*. Mit (3.6) zur Zeit t₁ ist die Klammer mindestens

```
(1−δ)γ* · { 1 − P(t_δ > t) − λ* ∫₀^{t₁} P(t_δ > t−s) ds } ≥ (1−δ)γ* · (1 − φ_δ(s₁)).
```

Wähle erst δ und ε mit (1−δ)²γ\* > (1+ε)/R0, dann s₁ mit φ_δ(s₁) ≤ δ. Der Rest des Beweises gilt wörtlich mit (1−δ)² statt (1−δ). ∎

## 4. Satz 3: Unter K2 bleibt die Infektion auf Dauer

**Unter 2.1, 4.1, 4.3′, λ̄₀ stetig, λ̄ von beschränkter Variation, R0 > 1/γ\*, F(0) > 0 und S(0) > 0 ist liminf F(t) > 0 für t → ∞.**

R0 ≤ λ\* E η < ∞.

**Schritt 1: S(t) ≥ σ₀ > 0 für alle t ≥ 0.** Weil γ nichtfallend und ≤ 1 ist und F ≤ λ\*, gilt für s < t: S(t) ≥ e^(−λ\*(t−s)) S(s). Das gibt S(t) ≥ e^(−λ\*L) S(0) auf [0, L]. Sei nun φ = φ_{1/2}, L mit φ(L) ≤ 1/4 und t ≥ L. Die Masse in (3.6), deren Empfänglichkeit unter γ\*/2 liegt, ist höchstens

```
P(t_½ > t) + ∫₀^{t−L} P(t_½ > t−s) n(s) ds + ∫_{t−L}ᵗ n(s) ds ≤ φ(L) + S(t)(e^(λ*L) − 1),
```

denn n(s) ≤ λ\*S(s) ≤ λ\* e^(λ\*(t−s)) S(t). Also S(t) ≥ (γ\*/2)(3/4 − S(t) e^(λ\*L)), und das löst man nach S(t) auf. S(0) > 0 braucht dieser Schritt nur für t < L, entscheidend ist es in Schritt 2.

**Schritt 2: F(t) > 0 für alle großen t.** Es ist F ≥ σ₀ λ̄ ∗ F, also F ≥ σ₀ᴺ λ̄^(∗N) ∗ F. λ̄ ist rechtsstetig und nicht null, also λ̄ ≥ a > 0 auf einem Intervall [b, b+d]. Dann ist λ̄^(∗N) > 0 auf (Nb, N(b+d)). Für N > b/d überlappen sich diese Intervalle zu aufeinanderfolgenden N und decken alles ab einer Zeit ab. F ist nahe 0 positiv, weil λ̄₀ stetig und F(0) > 0 ist.

**Schritt 3: Wachstum bei kleinem F.** Wähle δ, ε, s₁ wie in Satz 2 und c₂ > 0 mit (1−δ)²γ\* e^(−c₂s₁) ≥ (1+ε)/R0. Die Rechnung aus Satz 2 mit t₁ = t−s₁ zeigt: Ist t ≥ s₁ und F ≤ c₂ auf [t−s₁, t], dann S(t) ≥ (1+ε)/R0.

*Hilfssatz W.* Ist y stetig und positiv auf [A, ∞) und y(t) ≥ (1+ε)∫₀^{t−A} p(u) y(t−u) du für t ≥ A, dann ist y unbeschränkt. *Beweis:* Wähle K und α > 0 mit (1+ε)∫₀ᴷ p(u)e^(−αu)du = 1. Sei 2m das Minimum von y auf [A, A+K]. Dann y(t) > m e^(α(t−A−K)) dort. Wäre t' > A+K die erste Zeit mit Gleichheit, dann y(t') ≥ (1+ε)∫₀ᴷ p(u) y(t'−u) du > m e^(α(t'−A−K)), Widerspruch.

Also ist F ≤ c₂ auf [T, ∞) unmöglich: Ab T+s₁ wäre F ≥ (1+ε) p ∗ F, mit Schritt 2 wäre F unbeschränkt. F > c₂ gilt also zu beliebig späten Zeiten.

**Schritt 4: Grenzübergang.** F − I(0)λ̄₀ ist Lipschitz (λ̄ von beschränkter Variation, n ≤ λ\*), λ̄₀ → 0. Für tₙ → ∞ konvergiert F(tₙ+·) nach Teilfolge lokal gleichmäßig gegen ein y auf ℝ und n(tₙ+·) schwach-\* gegen ein ν mit

```
y = λ̄ ∗ ν auf ganz ℝ,   σ₀ y ≤ ν ≤ y ≤ λ*.
```

*(a) Ist y(0) = 0, dann y ≡ 0.* Aus y ≥ σ₀ᴺ λ̄^(∗N) ∗ y folgt y = 0 auf (−N(b+d), −Nb) für alle N, also auf (−∞, −D]. Für t ≥ −D ist y(t) ≤ λ\* ∫_{−D}ᵗ y, nach Gronwall y = 0.

*(b) Schluss.* Angenommen F(tₙ) → 0 mit tₙ → ∞. Sei rₙ die letzte Zeit vor tₙ mit F(rₙ) ≥ c₂, also F(rₙ) = c₂. Nach Schritt 3 gilt rₙ → ∞, nach (a) tₙ − rₙ → ∞. Verschiebe um rₙ. Der Grenzwert y hat y(0) = c₂ und y ≤ c₂ auf [0, ∞). Auf [s₁, ∞) ist ν ≥ ((1+ε)/R0) y nach Schritt 3, also y(t) ≥ (1+ε)∫₀^{t−s₁} p(u) y(t−u) du. Wie in Schritt 2 ist y ab einer Zeit positiv, denn y(0) > 0. Nach Hilfssatz W ist y unbeschränkt, Widerspruch. ∎

Ohne S(0) > 0 ist Satz 3 falsch, siehe das Beispiel mit I(0) = 1 in Abschnitt 1.

## 5. Satz 4: Auch korrigiert ist das Gleichgewicht oft instabil

Hier ist γ = 1_[ζ,∞) mit einer Zufallszeit ζ ≥ η, E ζ < ∞. Dann γ\* = 1, S\* = 1/R0, F\* = (R0−1)/E ζ (Corollary 4.1 der Arbeit). Lineare Störungen e^(zt) führen auf (Laplace-Transformierte p̂)

```
1 + F* · (1 − E e^(−zζ))/z = p̂(z),   z ≠ 0.                                            (C)
```

*(Herleitung: für große Zeiten S = 1 − ∫ P(ζ > u) n(t−u) du und F = ∫ λ̄(u) n(t−u) du, n = S·F linearisieren.)*

**Satz 4 (langer fester Schutz).** Sei ζ = η + θ mit festem θ, η, λ und R0 > 1 fest, m = ∫ t p(t) dt < ∞ (mittlere Generationszeit). Dann hat (C) für alle genügend großen θ eine Lösung mit positivem Realteil, z = w/θ mit w = 2πi + (1/θ)(4π²m/(R0−1) − 2πi E η) + o(1/θ).

*Beweis.* Mal z durch F\*, mit w = zθ, ε = 1/θ, c = R0−1:

```
1 − e^(−w) E e^(−εwη) + (w(1 + εEη)/c)(1 − p̂(εw)) = 0.
```

Gleichmäßig auf beschränkten Mengen mit Re w ≥ 0 ist E e^(−εwη) = 1 − εwEη + o(ε) und 1 − p̂(εw) = εwm + o(ε). Mit w = 2πi + u wird daraus u = −ε(m w²/c + w Eη) + o(ε), also u = ε(4π²m/c − 2πi Eη) + o(ε) auf der Scheibe |u − εu₀| ≤ εr, u₀ = 4π²m/c − 2πi Eη, 0 < r < 4π²m/c. Diese Scheibe liegt in Re u > 0, die rechte Seite bildet sie für kleines ε stetig in sich ab. Brouwer gibt den Fixpunkt. ∎

Zum Beispiel erfüllt λ = β·1_[0,η) mit exponentiellem η K1. Für andere λ muss man 4.4 an λ̄ prüfen. K2 ist erfüllt, wenn λ̄ von beschränkter Variation, λ̄₀ stetig und I(0) < 1 ist. Stetig ist λ̄₀ etwa für λ = β·1_[0,η) und ξ = Uη mit unabhängigem, auf [0, 1] gleichverteiltem U.

„Instabil“ heißt in Satz 4 und 5: (C) hat eine Nullstelle mit positivem Realteil. Den Schritt zum nichtlinearen Modell behandelt Abschnitt 6.

**Satz 5 (großes R0, feste Schutzdauer ζ, η ≤ ζ, p fest).** Ist ∫ sin(2πkt/ζ) p(t) dt > 0 für ein k ≥ 1, dann hat (C) für alle genügend großen R0 eine Lösung mit positivem Realteil. Das gilt mit k = 1 immer, wenn die Ansteckung höchstens bis ζ/2 dauert, der Schutz danach also mindestens so lang ist wie Latenz und Ansteckung zusammen.

*Beweis.* (C) heißt 1 − e^(−ζz) = (z/F\*)(p̂(z) − 1), F\* → ∞. Nahe z = iω, ω = 2πk/ζ, gibt der Satz über implizite Funktionen z = iω + (iω/(ζF\*))(p̂(iω) − 1) + O(F\*⁻²), mit Realteil (ω/(ζF\*)) ∫ sin(ωt)p(t)dt + O(F\*⁻²). ∎

**Satz 5 ist bekannt.** Diekmann und Montijn 1982 beweisen für dieses Modell mehr: Mit wachsendem R0 überqueren Nullstellen die imaginäre Achse nur von links nach rechts, und zwar genau ein Paar zu jedem n ≥ 1 mit ∫ sin(2πnt/ζ)p(t)dt > 0. Auch der Zusatz mit ζ/2 steht dort. Siehe `BERICHT.md`, Abschnitt 3.

**Einzelfälle** (`instab.py`, `results/instab.txt`), Nullstellen mit Krawczyk-Test in Intervallrechnung, nur ein Programm:

| Modell | erfüllt | Nullstelle von (C) |
|---|---|---|
| Ansteckung exponentiell, Mittel 1, dann fester Schutz 10, R0 = 2: z² + az + a(1−e^(−10z)) = 0, a = 1/11 | K1 | 0,018949… + 0,386489…i |
| Ansteckung genau 1, dann Schutz 5, R0 = 2: z + (1−e^(−6z))/6 − (1−e^(−z)) = 0 | K2 | 0,066798… + 0,703036…i |

Die zweite Zeile bestätigt die Rechnung von Justus (0,0668 + 0,7030i).

## 6. Was Instabilität hier zeigt und was nicht

- **Conjecture 4.2** (genau eine beschränkte positive Lösung auf ganz ℝ) ist damit in der korrigierten Fassung falsch, *wenn* der Standardsatz über instabile Mannigfaltigkeiten für diese Gleichung gilt: Es gibt dann eine zweite Lösung, die für t → −∞ aus dem Gleichgewicht kommt. Für das erste Modell der Tabelle, eine Differentialgleichung mit fester Verzögerung, ist das Lehrbuchwissen. Hier nicht ausgeführt.
- Für feste Schutzdauer ζ geht es ohne diesen Satz: Diekmann und Montijn 1982 leiten aus einem Satz von Gripenberg ab, dass unter milden Annahmen eine periodische Lösung abzweigt. Sie wäre nahe der Abzweigung eine zweite beschränkte positive Lösung auf ganz ℝ. Den Satz von Gripenberg habe ich nicht gelesen.
- **Conjecture 4.1** ist damit noch nicht streng widerlegt. 4.1(iii) erlaubt nur besondere Anfänge (jeder ganz empfänglich oder gerade infiziert). Es fehlt der Nachweis, dass ein solcher Anfang nicht ins Gleichgewicht läuft. In `sim.py` blieb bei vier erlaubten Anfängen eine Welle. Den Nachweis bearbeitet ein anderer Auftrag.
- Die Arbeit nennt beide Fassungen gleichwertig. Gezeigt wird dort nur 4.2 ⇒ 4.1. Die Umkehrung ist nicht begründet, denn 4.2 spricht über alle Lösungen auf ℝ, 4.1 nur über Lösungen mit erlaubtem Anfang.
