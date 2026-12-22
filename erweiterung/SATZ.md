# Geburten, Latenzzeit, Ansteckung vor Symptomen: Trägt die Funktion V?

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweise von Hand, nicht in Lean. Ein Prüfer hat sie gelesen und im Beweis keinen Fehler gefunden
(`pruefungen/pr-035.md`, Stand `e30adde`). Seine fünf kleinen Befunde sind danach eingearbeitet, diese Änderungen hat er nicht gelesen. Kein Mathematiker hat das gelesen.
Neuheit ist **nicht** geprüft (Abschnitt 8).

## 1. Antwort

| Modell, beliebig viele Städte | Ergebnis |
|---|---|
| A. Geburten und Todesfälle (SIRS) | **Konvergenz ohne Zusatzbedingung**, sobald R0 > 1 |
| B. Latenzzeit (SEIRS), mit oder ohne Geburten | **Konvergenz ohne Zusatzbedingung**, sobald R0 > 1 |
| C. Ansteckung schon im ersten Stadium (SAIRS) | Konvergenz **unter Bedingung (K)**, sonst offen. Lokale Stabilität ohne Bedingung |

Die Gegenbeispielsuche fand in keinem der drei Modelle etwas (Abschnitt 7).

**Die Funktion wird dabei einfacher.** Der Entropieterm z ln(z/z*) aus `stufe2/bauform/SATZ.md` ist nicht nötig. Es reicht der klassische Term
G(q) = q − q* − q* ln(q/q*) in jeder Gruppe, mit passenden Gewichten. Im Grundmodell aus `ZIEL.md` ist das

```
V = Σ_i c_i [ G(x_i) + G(y_i) + y_i* G(z_i) ] .
```

Diese V wächst am ganzen Rand über alle Grenzen, auch für z → 0. Die eigene Schranke für z im alten Beweis entfällt.

## 2. Modell und Bezeichnungen

Alles wird für Modell C gerechnet, B ist ein Sonderfall. Der Stadtindex i fehlt, wo nur eine Stadt vorkommt.

```
x' = μ(1 − x) + δ z − x f            f_i = Σ_j ( W^A_ij a_j + W^I_ij y_j )
a' = x f − (α + κ + μ) a             x + a + y + z = 1
y' = α a − (γ + μ) y
z' = κ a + γ y − (δ + μ) z
```

a ist das erste Stadium nach der Ansteckung, y das zweite. μ ist Geburten- und Sterberate, Neugeborene sind empfänglich, die Krankheit tötet nicht.

**Voraussetzungen:** α, γ, δ > 0, μ, κ ≥ 0, je Stadt verschieden. W^A, W^I ≥ 0, W^A + W^I irreduzibel (bei n = 1: positiv), keine Spalte von W^I ist null.

- **Modell B (SEIRS):** W^A = 0 und κ = 0. Dann heißt a „latent“.
- **Modell A (SIRS):** ohne a, also y' = x f − (γ + μ) y, z' = γ y − (δ + μ) z, f = W y.

`*` ist das endemische Gleichgewicht, alle Anteile positiv. Weiter

```
s = x/x*   ε = a/a*   v = y/y*   u = z/z*   ρ = ε/v   τ = v/u        h(r) = r − 1 − ln r ≥ 0
β^A_ij = c_i x_i* W^A_ij a_j*      β^I_ij = c_i x_i* W^I_ij y_j*     B_i = Σ_j (β^A_ij + β^I_ij)
q_j = (Σ_i β^I_ij)/B_j             D = c δ z*                         M = a* + y*
p = κ a*/(κ a* + γ y*)             k = a* − p M                       θ = k/M = a*/M − p
```

c > 0 ist so gewählt, dass Zeilen- und Spaltensummen von β^A + β^I gleich sind (wie im Hauptsatz). q ist der Anteil der Ansteckungen, der von Stadium zwei
ausgeht, p der Anteil der Genesungen direkt aus Stadium eins. Es ist B = cμ(1 − x*) + D (aus x' = 0) und B = c(α + κ + μ) a*.

**Bedingung (K):** 0 ≤ θ_i ≤ q_i in jeder Stadt.

In Modell B ist p = 0 und q = 1, also θ = a*/(a* + y*) < 1 = q. **Dort gilt (K) immer.** Was (K) in C heißt, steht in Abschnitt 6.

## 3. Satz

**A.** Mit `V = Σ_i { c_i [G(x_i) + G(y_i)] + c_i δ_i y_i*/(δ_i + μ_i) · G(z_i) }` gilt für x, y, z > 0

```
V' = − Σ_ij β_ij h(s_i v_j/v_i) − Σ_i c_i μ_i [ h(1/s_i) + x_i* h(s_i) ]
     − Σ_i D_i [ (1 − x_i)( h(u_i/s_i) + h(1/u_i) ) + x_i h(1/s_i) ]           (β_ij = c_i x_i* W_ij y_j*)
```

**B und C.** Mit

```
V = Σ_i { c_i [G(x_i) + G(a_i)] + (q_i B_i + D_i k_i)/((γ_i + μ_i) y_i*) · G(y_i) + D_i M_i/((δ_i + μ_i) z_i*) · G(z_i) }
```

gilt für x, a, y, z > 0

```
V' = − Σ_ij [ β^A_ij h(s_i ε_j/ε_i) + β^I_ij h(s_i v_j/ε_i) ] − Σ_i c_i μ_i [ h(1/s_i) + x_i* h(s_i) ]
     − Σ_i (B_i − D_i) q_i h(ρ_i) − Σ_i D_i R_i

R = q h(ρ) + (1 − x)( h(u/s) + h(1/u) ) + x h(1/s) − k (ρ − 1)(τ − 1)
```

Unter (K) ist R ≥ 0, und V' = 0 gilt nur im Gleichgewicht.

Für B ohne Geburten lauten die Gewichte schlicht: `V = Σ c_i [ G(x) + G(a) + (1 + a*) G(y) + (a* + y*) G(z) ]`.

## 4. Beweis

**Schritt 1, x, a und der Teil qB von y.** Es ist c x f = s Σ_j(β^A_ij ε_j + β^I_ij v_j) und y' = (γ + μ) y* (ε − v). Einsetzen gibt je Stadt

```
Σ_j(β^A_ij ε_j + β^I_ij v_j) − (1 − q)Bε − qBv                          (hebt sich über alle Städte auf: Spaltensummen)
− Σ_j β^A_ij (s ε_j/ε_i − 1) − Σ_j β^I_ij (s v_j/ε_i − 1) − qB(ε/v − 1)
+ cμ(1 − 1/s)(1 − x* s) + D u (1 − 1/s)
```

Man schreibt r − 1 = h(r) + ln r. Die Logarithmen von ε und v heben sich wegen der Spaltensummen ebenfalls auf, es bleibt −Σ_i B_i ln s_i. Mit
B = cμ(1 − x*) + D wird der Rest der letzten Zeile zu −cμ[h(1/s) + x* h(s)] − D[ln s − u + u/s].

**Schritt 2, z und der Teil Dk von y.** Es ist z' = (δ + μ) z* (pε + (1 − p)v − u). Zusammen mit dem Rest aus Schritt 1 steht D mal −R mit

```
R = q h(ρ) + ln s − u + u/s + M(1 − 1/u)(u − pε − (1 − p)v) + k(1 − 1/v)(v − ε) .
```

Aus k = a* − pM folgt M(pε + (1 − p)v) = a*ε + y*v − k(ε − v). Die Anteile summieren sich zu 1, im Zustand und im Gleichgewicht, also
Mu − a*ε − y*v = (1 − x*)u − (1 − x) = u − 1 + x − x*u. Damit

```
R = q h(ρ) + { ln s − u + u/s + (1 − 1/u)(u − 1 + x − x* u) } + k(ε − v)[ (1 − 1/u) − (1 − 1/v) ] .
```

Mit x* = x/s ist die geschweifte Klammer gleich (1 − x)(h(u/s) + h(1/u)) + x h(1/s): Beide Seiten sind linear in x und stimmen für x = 0 und x = 1 überein.
Der letzte Term ist k(ρ − 1)(1 − τ). Das ist die Formel aus dem Satz. **Teil A** ist dieselbe Rechnung ohne a: p = 0, k = 0, y* statt M. ∎

Teil A ist damit fertig, dort sind alle Terme ≤ 0. In B und C bleibt der Term −k(ρ − 1)(τ − 1). Er stört nur, wenn ρ − 1 und τ − 1 dasselbe Vorzeichen haben.

**Schritt 3, R ≥ 0 unter (K).** Zwei Vorbemerkungen:

- h ist konvex, also (1 − x) h(1/u) + x h(1/s) ≥ h(1 + g) mit g = (1 − x)/u + x/s − 1.
- Teilt man beide Summen der Anteile passend durch u und zieht sie voneinander ab, folgt **g = a*(ρτ − 1) + y*(τ − 1)**.

*Fall 1: ρ < 1, τ < 1.* Dann ist g < 0. Mit g' = −g ist 0 < g' < 1 und g' ≥ M(1 − τ), weil 1 − ρτ ≥ 1 − τ. Der Störterm ist
k(1 − ρ)(1 − τ) ≤ θ g'(1 − ρ). Für 0 < r < 1 ist h(1 − r) > r²/2, also

```
R ≥ h(1 − g') + q h(ρ) − θ g'(1 − ρ) > g'²/2 + q(1 − ρ)²/2 − θ g'(1 − ρ) ≥ (√q − θ) g'(1 − ρ) ≥ 0 ,
```

denn θ² ≤ θ ≤ q.

*Fall 2: ρ > 1, τ > 1.* Sei T = ρ − 1. Aus ρτ − 1 ≥ ρ(τ − 1) folgt g ≥ (τ − 1)(a*ρ + y*) = (τ − 1)(M + a*T). Der Störterm ist also

```
k T (τ − 1) ≤ g θT/(1 + (a*/M)T) ≤ g ψ   mit  ψ = θT/(1 + θT),   weil θ ≤ a*/M ist.
```

Das Minimum von h(1 + g) − ψg über g > −1 ist ψ + ln(1 − ψ) = −A(θT) mit A(t) = ln(1 + t) − t/(1 + t). Sei E(t) = t − ln(1 + t) = h(1 + t). Es ist
E(0) − A(0) = 0 und (E − A)'(t) = (1 − 1/(1 + t))² ≥ 0, also A ≤ E. E ist konvex mit E(0) = 0, also E(θT) ≤ θE(T). Zusammen

```
R ≥ q E(T) − A(θT) ≥ θ E(T) − E(θT) ≥ 0 .
```

*Sonst* ist der Störterm nicht negativ in R, und alle Terme sind ≥ 0.

**Schritt 4, Gleichheit.** Alle c, D, B, q sind positiv. In Fall 1 ist R > 0. In Fall 2 ist R > 0, falls θ > 0 (dann ist A(θT) < E(θT)), und falls θ = 0, weil
q h(ρ) > 0 ist. Sonst verlangt R = 0, dass jeder Term null ist: ρ = 1 und, wegen 0 < x < 1, u = 1 und s = 1. Aus u = s = 1, ε = v und den Summen folgt
ε = v = 1. ∎

## 5. Folgerungen

**Schwelle.** R0 ist der Spektralradius von K mit K_ij = W^A_ij/r_j + W^I_ij α_j/(r_j (γ_j + μ_j)), r = α + κ + μ. In A ist K_ij = W_ij/(γ_j + μ_j).

1. **Bei R0 > 1 gibt es ein endemisches Gleichgewicht.** Sei J_i die Zahl der Neuansteckungen je Zeit. Alle Anteile sind Vielfache von J_i, also 1 − x_i = T_i J_i mit
   T_i > 0. Gesucht ist J > 0 mit J_i = (1 − T_i J_i)(KJ)_i, also J = Φ(J), Φ_i(J) = (KJ)_i/(1 + T_i (KJ)_i). Φ ist monoton und durch 1/T_i beschränkt. Für den
   Perron-Vektor w von K und kleines η > 0 ist Φ(ηw) ≥ ηw. Die Folge Φ(Φ(…ηw)) steigt also gegen ein solches J. Aus Φ_i < 1/T_i folgt x_i > 0.
   **Es gibt nur eines, auch in C ohne (K).** Für 0 < t < 1 und J > 0 ist Φ(tJ) > tΦ(J) in jeder Stadt. Seien J ≠ J' zwei positive Fixpunkte, so benannt, dass
   t = min_i J_i/J'_i < 1 ist. Dann ist J = Φ(J) ≥ Φ(tJ') > tΦ(J') = tJ' in jeder Stadt, Widerspruch zur Wahl von t.
2. **Aus einem Start mit Infizierten wird sofort alles positiv.** Jede Größe erfüllt q' ≥ −Cq + Zufluss, was positiv ist, bleibt es. a > 0 macht y > 0, y > 0 macht
   z > 0, z > 0 macht x > 0. Eine Stadt ohne Infizierte hat x + z = 1, also auch sofort x > 0. Von einer Stadt mit y > 0 erreicht die Ansteckung mindestens eine Stadt
   (keine Spalte von W^I ist null). Dort sind dann a und y positiv, und über W^A + W^I erreicht sie alle Städte.
3. **Konvergenz bei R0 > 1.** Ab einem t_0 > 0 ist V endlich und fällt. V enthält in jeder Größe einen Logarithmus mit positivem Gewicht, also bleibt der Verlauf in einer
   kompakten Menge im Inneren. Dort ist V' < 0 außer im Gleichgewicht. Also läuft jeder Verlauf mit mindestens einer infizierten Stadt dorthin. Weil V dort ein
   strenges Minimum hat, ist das Gleichgewicht auch **stabil gegen kleine Störungen**. In A und B ohne, in C unter (K).
4. **Bei R0 ≤ 1 stirbt die Infektion aus**, in allen drei Modellen ohne (K). Sei ℓ > 0 der linke Perron-Vektor von K und
   L = Σ_j [ R0 ℓ_j a_j + (Σ_i ℓ_i W^I_ij) y_j/(γ_j + μ_j) ]. Dann ist L' = Σ_j ℓ_j f_j (R0 x_j − 1) ≤ 0. L' = 0 verlangt in jeder Stadt f_j = 0 oder x_j = 1. Nach
   Punkt 2 bleibt darin kein Verlauf mit Infizierten. Nach LaSalle gehen a und y gegen 0, danach auch z. Für C ist das bekannt (Ottaviano u. a., Theorem 6).

**Lokale Stabilität in C ohne (K).** Sei λ mit Re λ ≥ 0 ein Eigenwert der Linearisierung, (â, ŷ, ẑ) die Abweichung, x̂ = −â − ŷ − ẑ. Dann ist

```
[ λ + r + f*( 1 + S(λ) ) ] â_i = x_i* (W^A â + W^I ŷ)_i ,   S = α/(λ+γ+μ) + κ/(λ+δ+μ) + αγ/((λ+γ+μ)(λ+δ+μ)) .
```

Auf der imaginären Achse ist Re S > 0: Der Zähler des ersten und dritten Terms zusammen ist α[(δ+μ+γ)(γ+μ)(δ+μ) + ω²μ] > 0. S ist rechts davon beschränkt und
analytisch und geht im Unendlichen gegen 0, also ist dort Re S ≥ 0. Der Faktor links hat deshalb Betrag > r. Wegen |ŷ_j|/y_j* ≤ |â_j|/a_j* steht rechts
für die Stadt mit dem größten |â_i|/a_i* höchstens r|â_i|. Widerspruch. (Aus â = 0 folgt ŷ = ẑ = 0.) ∎

## 6. Was Bedingung (K) in Modell C bedeutet

- θ ≥ 0 heißt genau **κ ≤ γ**: Aus dem ersten Stadium genest man höchstens so schnell wie aus dem zweiten.
- Werden **alle** Infizierten später symptomatisch (κ = 0), und gilt W^A_ij = η_j W^I_ij, dann ist (K) dasselbe wie

  ```
  η ≤ ( α/(γ + μ) )² ,   bei μ = 0 also  Ansteckungskraft vor Symptomen / mit Symptomen ≤ (Dauer mit Symptomen / Dauer davor)² .
  ```

  Es genügt α ≥ γ + μ und η ≤ 1. Ohne Geburten (μ = 0) heißt das: Die Phase vor den Symptomen dauert im Mittel nicht länger als die mit Symptomen und ist nicht
  ansteckender. Mit Geburten reicht der Vergleich der Dauern nicht: Bei κ = 0, α = γ = μ = 1, η = 1 sind beide gleich lang, aber θ = 2/3 und q = 1/3.
- Bei κ = γ ist θ = 0, (K) gilt also immer, für beliebige W^A und W^I. Das ist der Fall δ_A = δ_I bei Ottaviano u. a. (Theorem 15). Dort steht eine weitere Bedingung, hier
  nicht. Dafür erlaubt ihr Modell eine Impfung der Empfänglichen, unseres nicht.

**Außerhalb von (K)** wird V' für diese Gewichte manchmal positiv, nachgerechnet in 8 von 1.500 Zufallsnetzen. Das trifft nur die Funktion, nicht die Aussage: 200 simulierte
Netze dieser Art liefen alle ins Gleichgewicht. (K) ist hinreichend, wahrscheinlich nicht nötig. Ob andere Gewichte (K)
überflüssig machen, ist offen. Ein Vorversuch dazu im Extremfall q = 0 hat kein abgelegtes Skript und zählt deshalb nicht als Hinweis. Eine Stadt mit κ ≠ γ ist laut Ottaviano u. a. (2021) dort als Vermutung 15 offen gelassen, bewiesen
ist sie für β_A < δ_I.

## 7. Suche nach Gegenbeispielen und Kontrollen

Hinweise, keine Belege. Programme vom selben Verfasser wie der Beweis. Alles mit `sh run_all.sh` in etwa 3 Minuten, Ausgaben in `results/`.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `identity.py` | Formeln für V' exakt symbolisch, 1 bis 3 Städte, mit Geburten | stimmen | falsches Gewicht fällt auf |
| `check_v.py` | V' direkt aus dem Modell, je 1.500 Netze mit 1 bis 5 Städten, 6 Mio. Zustände, auch nahe am Rand | A, B und C unter (K): nie > 0 | ohne den Zusatz k: B in 313 Zuständen > 0; A ohne G(z): 268.962 |
| `city_inequality.py` | kleinster Wert von R bei q = θ, gezielt minimiert | nie negativ | q = θ/3 wird negativ |
| `instability.py` | instabiles Gleichgewicht, B mit 1 und 2 Städten, C mit 1, **nur ohne Geburten** (μ = 0) | keines | 20 Immunstufen: gefunden |
| `simulate.py` | 100 Netze B, 200 Netze C außerhalb (K) | alle laufen ins Gleichgewicht | 20 Immunstufen: schwingt dauerhaft |
| `forced_city.py` | verstärkt eine SEIRS-Stadt periodische Schwankungen des Ansteckungsdrucks? | in der eingeschränkten Suche nicht, größtes Verhältnis 0,95 | 20 Immunstufen: 1,26 |

- `forced_city.py` rechnet ohne Geburten und schließt schwachen Ansteckungsdruck durch einen Strafterm aus. Bei schwachem, langsam schwankendem Druck geht das Verhältnis gegen 1.
- `check_v.py` hat für C unter (K) keine eigene Kontrolle mit Treffern. Möglich ist eine: Die Suche des Prüfers fand ohne den Zusatz k in 4 von 500 Netzen V' > 0
  (`pruefungen/pr-035.md`). Hier dient nur der Lauf außerhalb von (K) als Kontrolle.

**Wo es brechen muss:** Mit vielen Immunstufen gibt es dauerhafte Schwingungen. Der Beweis bricht dort in Schritt 2 an zwei Stellen. Erstens hängt z' dann nicht mehr von a und y ab,
sondern von einer Vorstufe, die nicht ansteckt. Zweitens gilt Mu − a*ε − y*v = u − 1 + x − x*u nicht mehr, weil die weiteren Stufen in der Summe der Anteile stehen.

**Zeitmittel statt V.** In Modell B gilt die Ein-Stadt-Ungleichung aus `stufe4/zeitmittel/SATZ.md`, Schritt 3, in der alten Form **nicht** mehr: Kleine schnelle Schwankungen von x
verletzen sie, wenn x*/z* groß ist (Rechnung in erster Ordnung, `versuche/latenzzeit-funktionen.md`). Man muss die Reserve q h(ρ) mitnehmen, dann folgt sie aus R ≥ 0. Einen eigenen
Beweisweg gibt das nicht.

## 8. Was bekannt ist

[V] Volltext gelesen, [T] Teile, [A] nur Abstract oder Suchauszug. Kurze Suche, kein MathSciNet, zbMATH oder Google Scholar.

- **SEIRS, eine Population:** gilt als gelöst. Lu und Lu 2017 (doi 10.1016/j.nonrwa.2016.12.005) laut Abstract ohne Einschränkung, mit der geometrischen Methode von Li und Muldowney [A].
  Neu wäre für eine Stadt höchstens die Funktion.
- **SEIRS, viele Gruppen:** Fan, Hao, Sun, Wei 2018, „Global stability of multi-group SEIRS epidemic models with vaccination“ (Int. J. Biomath. 11, 1850006) [A]. **Wichtigste Lücke:** Ob der
  Satz dort Bedingungen hat, konnte ich nicht lesen. Er könnte B ganz oder teilweise enthalten. Guo, Li und Shuai nennen laut Suchauszug ein Ergebnis von Thieme unter Einschränkungen.
- **SIRS mit Geburten, viele Gruppen:** Muroya, Enatsu, Kuniya 2013 unter Bedingungen [A], sonst wie im Literaturbericht.
- **SAIRS:** Ottaviano, Sensi, Sottile, arXiv 2202.02993 [T] und 2109.05122 [T]. Die globale Stabilität ohne Bedingungen heißt dort offen. **Schon bekannt** sind
  die lokale Stabilität für eine Stadt ohne Zusatzbedingung, auch mit Impfung (2109.05122, Theorem 10), und Existenz und Eindeutigkeit des Gleichgewichts für viele Städte (2202.02993,
  Theorem 9). Für viele Städte steht die lokale Stabilität dort unter Bedingungen (Theorem 10). Neuere Arbeiten dazu habe ich nicht systematisch gesucht.
- **Ohne Immunitätsverlust** lösen Earn und McCluskey, PNAS 2025, arXiv 2512.11003 [T], für eine Population eine sehr große Modellklasse mit denselben Termen G. Die Arbeit sagt ausdrücklich, dass
  Immunitätsverlust ausgeschlossen werden muss, weil es dann Modelle mit Schwingungen gibt.
- **Tang, Teng, Abdurahman 2017**, „A new Lyapunov function for SIRS epidemic models“ (doi 10.1007/s40840-016-0315-5), könnte den Term G(z) schon enthalten. Volltext nicht gelesen.

## 9. Lohnt sich Lean?

- **A: ja, geringer Aufwand.** Aufbau wie `lean/SIRS/Global/`, mit einer Rate mehr und einer einfacheren Funktion. Bringt nebenbei die lokale Stabilität.
- **B: ja, mittlerer Aufwand.** Eine Gruppe mehr. Existenz, Positivität und Gleichgewicht müssen neu bewiesen werden. Die Ungleichung selbst braucht nur Konvexität und zwei
  Abschätzungen in einer Variablen.
- **C: vorerst nein.** Der Satz hat eine Bedingung, die vermutlich nicht nötig ist.

Vorher sollte jemand Fan u. a. 2018 lesen. Auch der Prüfer kam nicht an den Volltext.

## 10. Schwache Stellen

1. Abschnitt 5 ist knapp. Existenz und Eindeutigkeit der Lösungen, LaSalle und Perron-Frobenius sind benutzt, nicht bewiesen.
2. Todesfälle durch die Krankheit, Impfung und Wanderung zwischen Städten sind nicht enthalten.
3. δ = 0 (lebenslange Immunität) ist ausgeschlossen. Das ist der bekannte Fall von Guo, Li und Shuai.
