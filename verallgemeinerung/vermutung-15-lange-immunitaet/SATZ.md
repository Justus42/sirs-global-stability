# Vermutung 15, eine Stadt: jedes R0 > 1, wenn die Immunität lange genug hält

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweis von Hand, nicht in Lean. Ein Prüfer aus einer anderen Sitzung hat den Stand `d0f7ef5` gelesen, der Beweis bestand (Pull Request 86, `pruefungen/pr-084.md`). Danach sind nur seine vier kleinen Textbefunde eingearbeitet. Kein Mathematiker hat das gelesen. Neuheit ist **nicht** gesichert.
Rechnungen in Gleitkomma sind Hinweise, keine Belege. Die Vermutung (arXiv 2109.05122) ist damit **nicht** entschieden, siehe Abschnitt 4. Modell: `verallgemeinerung/vermutung-15/SATZ.md` („Vorarbeit“), Abschnitt 2.

## 1. Antwort

r = α + κ + μ, g = γ + μ, **Γ = g r/(α + g)**. 1/Γ = (1 + α/g)/r ist die mittlere Dauer der Ansteckungsfähigkeit über beide Stadien.

**Satz.** Seien α, δ, g > 0, alle übrigen Raten ≥ 0, und

**(L)   6δ ≤ Γ,   ν + μ ≤ Γ,   δ + ν + μ ≤ 4g.**

Dann läuft für **jedes R0 > 1** und jede Aufteilung der Ansteckung auf β_A und β_I jeder Verlauf mit Infizierten in das endemische Gleichgewicht, und dieses ist stabil.
„Mit Infizierten“ heißt a(0) + y(0) > 0, bei β_I = 0 a(0) > 0.

In Worten: Die Immunität hält im Mittel mindestens sechsmal so lange wie die Ansteckungsfähigkeit, und Impfung plus Geburten laufen nicht schneller als die Genesung. Für κ > γ dürfen außerdem Immunverlust, Impfung und Geburten zusammen höchstens viermal so schnell sein wie das Ende des zweiten Stadiums (dritte Bedingung).

- **κ < γ, κ = γ und κ > γ** sind erlaubt. Für κ ≤ γ folgt die dritte Bedingung aus den ersten beiden (dann ist Γ ≤ g).
- Wegen Γ < r erzwingt (L) ν ≤ Γ − μ < α + κ, liegt also im Bereich G > 0 (ν < α + κ + γ + μ) von `vermutung-15-schwelle/`.
- **Beispiel:** erstes Stadium im Mittel 3 Tage, danach immer das zweite mit 7 Tagen (α = 1/3, κ = 0, γ = 1/7 je Tag), Immunität 1 Jahr, Impfrate ν = 1/200 je Tag, Lebensdauer 80 Jahre. Dann ist 1/Γ = 10 Tage, verlangt sind also mindestens 60 Tage Immunität. Für jedes q reichte hier bisher nur `vermutung-15-schwelle/`, bis R0 = 1,93.

**Gestützt auf:** Für R0 ≤ 1 + T/(T + G) gilt der Satz aus `vermutung-15-schwelle/` (Status behauptet). Neu ist alles **oberhalb** dieser Grenze. Dort braucht der Beweis keinen früheren Satz des Projekts, nur den Frequenzsatz (KYP), und den nur für κ ≤ γ.

## 2. Beweis oberhalb der Grenze

𝒢(w) = w − w* − w* ln(w/w*), Dach heißt Abweichung vom Gleichgewicht, z = Anteil der Immunen.

### Schritt 0, Vereinfachen

**Geburten.** Mit λ = δ/(δ + μ) erfüllen λx, λa, λy das Modell ohne Geburten mit κ + μ, γ + μ, ν + μ statt κ, γ, ν und β/λ statt β. R0, Γ, T, G bleiben gleich. Ab jetzt μ = 0, x + a + y + z = 1.

**Einheiten.** Zeit so, dass Γ = 1. Bevölkerung so, dass a* + y* = 1 (die Gesamtzahl ist dann nicht mehr 1). Mit m = α + γ und ℓ = x*:

a* = γ/m, y* = α/m, ra* = Γ(a* + y*) = 1, rγ = m, δz* = νℓ + 1.

(L) heißt jetzt δ ≤ 1/6, ν ≤ 1, δ + ν ≤ 4γ. Kurz n = νℓ, t = δℓ, K = 1 + n = δz*, b₀² = 1 − κ falls κ ≤ 1. Es gilt 1 − κ = α(γ − κ)/m, also κ ≤ 1 genau für κ ≤ γ.

**R0.** Aus R0 = X₀/x* folgt R0 − 1 = (1 + δ)/(n + t). R0 > 1 + T/(T + G) heißt damit

(0)   n + t < 1 + δ + (ν + δ)(1 + (κ − ν)/m).

### Schritt 1, der Anteil des zweiten Stadiums fällt heraus

Sei q der Anteil des zweiten Stadiums an den Ansteckungen im Gleichgewicht, s = x/x*, e = a/a*, ρ = (y/y*)/e, φ̂ = δẑ − νx̂. Für V₁ = 𝒢(x) + 𝒢(a) + (q/(αa*)) 𝒢(y) gilt

(1)   V₁' = (1 − 1/s)φ̂ − [(1 − q)(s + 1/s − 2) + q(sρ + 1/ρ + 1/s − 3)].

Beide runden Klammern sind mindestens **ψ(s) = 2√s + 1/s − 3** ≥ 0. Die Differenzen sind (√s − 1)² und (√(sρ) − 1/√ρ)². Also für jedes q

(2)   V₁' ≤ (1 − 1/s)φ̂ − ψ(s).

### Schritt 2, eine quadratische Form in ẑ und ŷ

Aus â = −x̂ − ŷ − ẑ folgt exakt linear

(3)   ẑ' = (γ − κ)ŷ + (ν − κ)x̂ − (κ + δ)ẑ,   ŷ' = −α(x̂ + ẑ) − mŷ.

Gesucht ist eine quadratische Form S₁ in (ẑ, ŷ) und eine Zahl p ≥ 0 mit

(4)   S₁' ≤ p x̂² − ẑ² − x̂ẑ.

**Fall κ ≤ γ.** Die Matrix in (3) ist stabil, ihr charakteristisches Polynom ist λ² + (m + κ + δ)λ + m(1 + δ). Die Übertragung von x̂ nach ẑ ist ((ν − κ)λ − m(1 − ν)) durch dieses Polynom. Mit ω² = mu, σ = (m + κ + δ)²/m und
b = 1 − κ + (ν − κ)(ν + δ)/m lautet die Frequenzbedingung zu (4)

(5)   p[(1 + δ − u)² + σu] − bu + (1 − ν)(ν + δ) > 0 für alle u ≥ 0.

Sie gilt streng, auch bei u → ∞, für jedes **p > p₀ = max(b, 0)/σ** (hier wird ν ≤ 1 benutzt). Nach dem Frequenzsatz in der strikten Fassung (Quelle in der Vorarbeit, Schritt 4) gibt es S₁.

Größe von p₀ und t. Mit γ − κ = m − κ − α ist (m − κ)² ≥ 4α(γ − κ) = 4mb₀², also √m ≥ 1 + b₀. Ferner m + κ ≥ m ≥ 1, (m + κ)² = (m − κ)² + 4mκ ≥ 4m, also m + κ ≥ 2 und (m + κ + δ)² ≥ 4(m + δ).

- *κ ≤ ν:* Dann ist ν − κ ≤ b₀², also p₀ ≤ b₀²(m + δ + ν)/(m + κ + δ)² ≤ 1/4 + ν b₀²/(4(1 + b₀)²) ≤ 1/4 + ν/16 ≤ 5/16. (0) gibt n + t < 1 + 2δ + ν ≤ 7/3. Wegen n/t = ν/δ ≥ 6ν ist t < (4/3 + ν)/(1 + 6ν) ≤ 4/3.
  Daraus p₀t < 1/3, denn 3(4 + ν)(4/3 + ν) ≤ 16(1 + 6ν), und p₀t² < 4/9.
- *ν < κ:* Dann ist b ≤ b₀², also p₀ ≤ b₀²m/(m + κ)² ≤ b₀²/4. Ferner (κ − ν)/m ≤ (1 − b₀²)/(1 + b₀)² = w mit w = (1 − b₀)/(1 + b₀) ≤ 1 − b₀. (0) gibt n + t < 3,5 und, mit δ/(ν + δ) malgenommen,
  t < 1 + 2δ + δw ≤ (8 + w)/6 ≤ 3/2. Daraus p₀t < b₀²(9 − b₀)/24 ≤ 1/3 und p₀t² < b₀²(9 − b₀)²/144 ≤ 4/9.

Alle Ungleichungen für p₀ sind streng. Man kann also p > p₀ so wählen, dass **p ≤ 1/3, pt ≤ 1/3, pt² ≤ 4/9**. Außerdem t ≤ 3/2 und n + t ≤ 7.

**Fall κ > γ.** Dann ist κ > 1 ≥ ν, und (4) gilt mit **p = 0**. Ausgeschrieben: S₁ = ½c₁ẑ² − c₂ẑŷ + ½c₃ŷ² mit c₂ = (κ − γ)/((κ − ν)(m + ν + δ) − α(κ − γ)), c₁ = (1 + αc₂)/(κ − ν), c₃ = (κ − ν)c₂/α.
Der Nenner von c₂ ist positiv, denn α(κ − γ) = m(κ − 1) ≤ m(κ − ν). Es gilt

(6)   S₁' = −x̂ẑ − [1 + (1 + αc₂)(ν + δ)/(κ − ν)] ẑ² − c₂ m(1 − ν)/α · ŷ².

Aus rγ = m folgt κ/m < 1/γ, also nach (0) n + t < 1 + 2δ + ν + (ν + δ)/γ ≤ 1 + 1/3 + 1 + 4 < 7. Nur hier wird δ + ν ≤ 4γ gebraucht.

### Schritt 3, das Lemma

Sei h = pt, k = pt², **ε = t(1 + K)/N, N = K² + Kt − k** und **V = V₁ + (δε/ℓ)S₁**. Mit Z = δẑ ist φ̂ = Z − n(s − 1), x̂ = ℓ(s − 1), und (2), (4) geben V' ≤ F mit

(7)   F = Z(s − 1)(1/s − ε) − n(s − 1)²/s − ψ(s) + ε(h(s − 1)² − Z²/t).

Aus z ≥ 0 und a + y ≥ 0 folgt −K ≤ Z ≤ δ − t(s − 1).

**Lemma.** Sei 0 < δ ≤ 1/6, n ≥ 0, t > 0, n + t ≤ 7, und entweder p = 0 oder 0 < p ≤ 1/3, h ≤ 1/3, k ≤ 4/9, t ≤ 3/2. Dann ist F < 0 für alle erlaubten Z und s > 0, s ≠ 1. Bei s = 1 ist F = −εZ²/t.

*Vorbereitung.* ψ(s) = (s − 1)²Φ(s)/s mit Φ(s) = (1 + 2√s)/(1 + √s)². Φ fällt, Φ' = −(1 + √s)⁻³, Φ ist konvex, also **Φ(s) ≥ (7 − s)/8** (Tangente bei 1). Für s ≥ 1 ist Φ ≥ 3/(4√s) ≥ 3/(2(1 + s)).
Für p > 0 ist k ≤ t/3, also N ≥ K(K + 2t/3). Immer ist N ≥ K², also ε/t ≤ 2. F ist in Z eine nach unten offene Parabel mit Scheitel Z₀ = t(s − 1)(1/s − ε)/(2ε), und der Scheitelwert erfüllt

(8)   s F(Z₀)/(s − 1)² = L(s) − n − Φ(s),   L(s) = t(1 − εs)²/(4εs) + εhs.   L ist konvex in s.

*Verkleinern von K.* N/(1 + K) hat nach K die Ableitung 1 + (t + k − 1)/(1 + K)², positiv und höchstens 1 + (t + k)/4. Bei festem t, p fällt also ε in K, und für s ≥ 1 fällt auch L(s) − n = N/(4s(1 + K)) − t/2 + εs(t/4 + h) − (K − 1), denn (1 + (t + k)/4)/4 < 1.
*Vergrößern von p bei K = 1.* dL/dp = t²[−1/(8s) + 2s(1 + t/2)²/N²] mit N ≤ 1 + t ist positiv für s ≥ 1. Auch ε und h wachsen in p. Für s ≥ 1 genügt darum bei L **K = 1 und entweder p = 0 oder das größte erlaubte p**: 1/3 für t ≤ 1, 1/(3t) für 1 ≤ t ≤ 4/3, 4/(9t²) für 4/3 ≤ t ≤ 3/2.
Damit bleiben Ungleichungen zwischen rationalen Funktionen von t allein. „Sturm“ heißt: in `symbolic.py` exakt durch Nullstellenzählung geprüft.

**Fall a: s < 1.**

*Z₀ ≤ −K.* Dann F ≤ F(−K), und exakt

(9)   F(−K) = −2√s + s[εK − n − εh(2 − s)],   2 + n − εK = ε(K²/t − h).

Zusammen F(−K) = −2√s + s[2 − c − εh(1 − s)] ≤ −√s · min(2, c) < 0 mit c = εK²/t = (1 + K)K²/N ≥ (1 + K)K/(K + t).

*Z₀ > −K.* Das heißt t(1 − s)(1/s − ε) < 2εK, also s > s₀, wobei s₀ hier Gleichheit gibt. Zu zeigen ist L(s) < n + (7 − s)/8 auf [s₀, 1). L minus rechte Seite ist konvex, es genügen die Enden.

- Bei 1: **(B1)** L(1) < n + 3/4. Nach dem Verkleinern reicht K = 1, dort Sturm.
- Bei s₀ ist Z₀ = −K, also nach (8) und (9) L(s₀) − n − Φ(s₀) ≤ −s₀^{3/2} min(2, c)/(1 − s₀)². Mit y = √s₀ und Φ − (7 − s)/8 = (1 − y)²(1 + 4y + y²)/(8(1 + y)²) genügt

  **(A)**   y³ min(2, c) > (1 − y)⁴(1 + 4y + y²)/8.

  Die linke Seite wächst in y, die rechte fällt. Aus der Gleichung für s₀ folgt s₀/(1 − s₀) = N/((1 + K)(2K + t(1 − s₀))) ≥ K/(2(1 + K)) ≥ 1/4, also s₀ ≥ 1/5.
  c ist mindestens (1 + K)K/(K + t) ≥ 2/(1 + t). *t ≤ 4:* c ≥ 2/5, (A) stimmt bei s₀ = 1/5. *t > 4:* Dann ist p = 0, K ≤ 8 − t < t und s₀/(1 − s₀) ≥ ½ · (K + t)/(2K + 0,8t) ≥ ½ · 2/2,8, also s₀ ≥ 1/4. Dazu c ≥ 2/8. (A) stimmt bei s₀ = 1/4.

**Fall b: 1 < s ≤ 1 + 2δ/t.** Zu zeigen ist L(s) − n < Φ(s). Es reicht K = 1, größtes p und das Intervall bis s̄ = 1 + 1/(3t).

- *t ≥ 1/14:* L(s) − (7 − s)/8 ist konvex. Bei 1 gilt (B1), bei s̄ **(B2)** L(s̄) < (7 − s̄)/8 (Sturm).
- *t < 1/14:* εs ≤ εs̄ = 2(t + 1/3)/(1 + t − k) ≤ 0,81 und h ≤ t/3, also εs(t/4 + h) ≤ 0,48t < t/2. Damit L(s) < (1 + t)/(8s) < 0,14/s < 3/(4√s) ≤ Φ(s).

**Fall c: s ≥ 1 + 2δ/t.** Hier ist Z₀ − (δ − t(s − 1)) = ½t(s − 1)(1 + 1/(εs)) − δ > 0. Der Scheitel liegt über der oberen Grenze, also F ≤ F(δ − t(s − 1)). Mit v = δ/(s − 1) ∈ (0, t/2] ist dieser Wert genau dann negativ, wenn

(10)   v + ε(v + δ)(1 − v/t) + εh(1 + δ/v) < t + n + Φ(1 + δ/v).

Wegen Z ≥ −K ist v ≥ δt/(K + δ). Die ersten beiden Summanden wachsen zusammen in v (Ableitung mindestens 1 − εδ/t ≥ 2/3), der dritte fällt, die rechte Seite wächst. Auf jedem Teilstück darf man also links in den ersten beiden Summanden das obere und sonst das untere Ende einsetzen. Teilung bei t/4:

- **(D1)**   t/2 + ½ε(t/2 + δ) + εh(1 + 4δ/t) < t + n + Φ(1 + 4δ/t),
- **(D2)**   t/4 + ¾ε(t/4 + δ) + εh(1 + (K + δ)/t) < t + n + Φ(1 + (K + δ)/t).

Beide sind bei δ = 1/6 am schärfsten. Beide sind bei K = 1 am schärfsten: Bei (D1) fällt links ε und wächst rechts n. Bei (D2) hängt zusätzlich (K + δ)/t von K ab. Das ändert „links minus rechts“ höchstens mit der Rate εp + (1/t)(1 + √s)⁻³ mit s = 1 + (K + δ)/t.
Hier ist εp ≤ 1/2, denn für p > 0 ist ε ≤ 2t/(1 + 2t/3) ≤ 3/2 (ε fällt in K). Wegen 1/t ≤ s − 1 ist der zweite Teil höchstens (√s − 1)/(1 + √s)² ≤ 1/8. Zusammen weniger als 1, und n wächst mit Rate 1.

- *p = 0, K = 1:* ε = 2t/(1 + t). Links in (D1) steht t/2 + t(t/2 + 1/6)/(1 + t) < t, in (D2) t/4 + t(3t/8 + 1/4)/(1 + t) < t. Beides kleiner als die rechte Seite.
- *p > 0, K = 1:* Die linken Seiten wachsen in p, die rechten hängen nicht davon ab. Mit dem größten p und den unteren Schranken für Φ: Sturm. ∎

### Schritt 4, Schluss

V' ≤ F ≤ 0, und V' = 0 nur bei x = x*, z = z*. Unter der Startbedingung werden x, a, y sofort positiv. Der Zustandsraum ist beschränkt, S₁ also auch, und V wächst bei x → 0, a → 0 und bei q > 0 auch bei y → 0 über alle Grenzen. Bei q = 0 hält y' = αa − γy auch y von 0 fern.
Nach LaSalle geht der Verlauf gegen eine invariante Menge mit x = x*, z = z*, also a + y = a* + y* und y' = α(a* + y*) − my. Ein für alle Zeiten, auch rückwärts, beschränkter Verlauf darin ist nur das Gleichgewicht.

*Stabilität.* V hat im Gleichgewicht ein strenges Minimum: Wäre V ≤ V(Gleichgewicht) in einem anderen Zustand mit x, a, y > 0, so wäre V entlang des Verlaufs von dort konstant, denn V fällt nicht mehr und geht gegen V(Gleichgewicht). Dann ist überall x = x*, z = z*. Bei q > 0 verlangt V' = 0 in (1) auch ρ = 1,
mit a + y = a* + y* also das Gleichgewicht. Bei q = 0 ist β_I = 0, und x' = 0 verlangt a = a*. Beides ist ein Widerspruch. V fällt nie, also ist das Gleichgewicht stabil. ∎

## 3. Nachgerechnet

`run_all.sh`, knapp eine Minute.

- `symbolic.py`: 30 Prüfungen, alle bestanden, 29 davon exakt. (A) bei s₀ = 1/5 ist mit 30 Dezimalstellen gerechnet (0,0358 gegen 0,0349). (1), (2), (5), (6), (8) bis (10), die Umrechnung der Geburten, (A), (B1), (B2), (D1), (D2).
- `lemma.py`: das Lemma direkt mit zufälligen Parametern und bestem Z, dazu die Schranken aus Schritt 2 an zufälligen Raten auf der Grenze. 0 Verstöße bei 238.000 Parametersätzen und 0 bei 21 Millionen Ratensätzen. Kontrolle: Mit δ = 0,3 statt höchstens 1/6 scheitert das Lemma in 261 von 20.000 Sätzen, mit δ = 0,5 in 1.726.
- `theorem.py`: V' aus dem ursprünglichen Modell mit Geburten. κ ≤ γ: 0 Verstöße bei 2.657 Ratensätzen. κ > γ: 0 bei 1.535. Kontrollen: Bei viel zu schnellem Immunverlust (δ zwischen 1,6 Γ und 7,4 Γ) scheitert die Funktion in 545 von 4.192 Fällen, mit halbiertem ε in 1.233.

## 4. Was offen bleibt

Jeweils soweit die anderen Sätze (Übersicht in `vermutung-15-schwelle/STAND.md`) nicht greifen. Für ν < α + κ + γ + μ nur bei R0 über der Grenze von dort, für ν ≥ α + κ + γ + μ bei jedem R0 > 1:

- **δ > Γ/6**, also kurze Immunität. Die 6 ist nicht scharf. Die Schranke 1/6 stammt aus den Abschätzungen, das Lemma selbst hielt numerisch noch bei δ = Γ/4 (20.000 Sätze ohne Verstoß), nicht mehr bei 0,3 Γ. Beliebig kurze Immunität schafft diese Funktion nicht (Kontrollen in Abschnitt 3).
- **ν + μ > Γ**, schnelle Impfung. Schritt 2 braucht ν ≤ 1.
- **κ > γ mit δ + ν + μ > 4g.**

Warum andere Wege dort nicht trugen: `versuche/vermutung-15-lange-immunitaet.md`. Kein Gegenbeispiel gefunden.

**Schwachstellen.** Zuerst zu lesen: (2) in Schritt 1, die Schranken für p₀ und t in Schritt 2, im Lemma die Rückführung auf K = 1 und größtes p. Der Frequenzsatz ist zitiert, nicht nachbewiesen.
