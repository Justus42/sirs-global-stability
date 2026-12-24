# Beliebige Abhängigkeit von den Empfänglichen: die offene Frage von Tang, Teng, Jiang

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweis von Hand, nicht in Lean. Eine andere Sitzung hat ihn am Stand `a3e7d72` gelesen: bestanden, acht kleine Befunde (Pull Request 91, `pruefungen/pr-089.md`).
Sie sind danach eingearbeitet, vor allem in Schritt 2 und Schritt 6 (iii). Kein Mathematiker hat das gelesen. Neuheit ist **nicht** geprüft (Abschnitt 6, nach der Prüfung um Literatur ergänzt).
Baut auf `verallgemeinerung/saettigung/SATZ.md` auf, hier **[S]**. Benutzt daraus Ungleichung (1), Satz 5(a) (nur: genau ein endemisches Gleichgewicht) und Punkt (i) im Schluss von Abschnitt 6b.
Satz 5(a) steht dort für g_j und a > 0. Der Beweis (steigende Abbildung Φ mit Φ(tF) > tΦ(F)) gilt wörtlich für g_ij und, mit T = 1/γ + 1/δ, für a = 0.

## 1. Antwort

Tang, Teng und Jiang (Taiwanese J. Math. 19, 2015, S. 1530, Remark 3) fragen, ob ihre Zusatzannahme (H\*) entbehrlich ist, ob also (H) allein für die globale Stabilität reicht. Vorausgesetzt sind immer (H), f_k(0) = 0, W irreduzibel und R0 > 1.

| Fall | Läuft jeder Verlauf mit Infizierten ins Gleichgewicht? |
|---|---|
| **Gleiche Sterberaten** in jeder Stadt, jedes steigende f, jedes g, beliebig viele Städte | **Ja, ohne (H\*)** (Satz, Teil 1) |
| Geschlossene Städte ohne Geburten und Todesfälle (Grundmodell von Gatti und Como mit f(S) statt S) | **Ja** (Teil 1). Bei Tang, Teng, Jiang nicht enthalten |
| **Verschiedene Sterberaten** mit (6), jedes steigende f | **Ja, wenn die Raten (D) erfüllen** (Teil 2). **Sonst offen** |
| Verschiedene Sterberaten mit (6), f(S) = S | Ja, wenn δ > 0 in jeder Stadt: schon in `hauptsatz/SATZ.md`, auch in Lean bewiesen und geprüft (`HAUPTSATZ_LEAN.md`) |
| Ohne (6) | Ja unter (A) und (D), **sonst offen**. Ausnahmen bei f(S) = S: für eine Stadt schon bekannt (Abschnitt 6), für Netze auch unter Bedingung (B) aus `verallgemeinerung/ohne-ordnung/SATZ.md` (behauptet) |
| Gegenbeispiel unter (H) | Keines gefunden (Abschnitt 5) |

**Remark 3 ist damit für gleiche Sterberaten ganz bejaht, für verschiedene nur zum Teil.** (D) ist streng: Bei 80 Jahren Leben, einer Woche Krankheit und einem Jahr Immunität erlaubt (D) eine zusätzliche Sterblichkeit von etwa 0,016 % der Infizierten,
bei zehn Jahren Immunität etwa 1,8 %. (D) gilt immer, wenn μ_3 + δ ≤ 4μ_1 ist, also bei sehr langer Immunität.

**Der Trick.** Die Immunen kommen in V gar nicht mehr vor. Bei gleichen Sterberaten genügt

```
V = Σ_i c_i [ r_i/(r_i + δ_i) · ∫_{x_i*}^{x_i} (1 − f_i(x_i*)/f_i(t)) dt  +  G(y_i) ] ,      r = μ + γ ,   G(q) = q − q* − q* ln(q/q*) .
```

Das kleinere Gewicht vor dem x-Glied ersetzt das Glied für z. Die Bedingung (X) aus [S], Satz 4(c), entfällt.

## 2. Modell und Voraussetzungen

Original, Modell (4), S. 1511, am PDF abgeglichen:

```
S_k' = b_k − Σ_j β_kj f_k(S_k) g_j(I_j) − μ_k1 S_k + δ_k R_k ,   I_k' = Σ_j β_kj f_k(S_k) g_j(I_j) − (μ_k2 + γ_k) I_k ,   R_k' = γ_k I_k − (μ_k3 + δ_k) R_k .
```

- **(H)**, S. 1512: f_k, g_k lokal Lipschitz und streng steigend, g_k(0) = 0, g_k'(0) > 0 existiert, I/g_k(I) streng steigend. **(6)** μ_k1 ≤ min(μ_k2, μ_k3). **(7)** β irreduzibel.
- **(H\*)**, S. 1529: eine Bedingung an f_k und das Gleichgewicht, für f(S) = S/(1 + λS) lautet sie dort μ_k1 S_k\* ≥ δ_k R_k\*.
- Offen, S. 1530: „whether we also can obtain the global asymptotical stability of the endemic equilibrium only under assumption (H)“. Offen, S. 1530–1531: Modell (4) ohne (6) und (H\*).
  Eine dritte offene Frage betrifft ein anderes Modell (SEIRS mit einer gemeinsamen Gruppe S). Dazu sagt dieser Text nichts.
- f_k(0) = 0 steht nicht in (H). Die Arbeit benutzt es aber stillschweigend: Im Beweis von Lemma 1 (S. 1513) rechnet sie bei S = 0 mit S' = b + δR. Ohne das kann S negativ werden. Ich setze es voraus.

**Maßstab** wie in [S], 6b: Einheit je Stadt ist b_k/μ_k1. Der Stadtindex fehlt, wo nur eine Stadt vorkommt. a = μ_1, r = μ_2 + γ, d = μ_3 + δ.

```
x' = a(1 − x) + δz − J ,    y' = J − r y ,    z' = γy − d z ,        J_i = f_i(x_i) Σ_j W_ij g_ij(y_j)
```

**Was der Beweis braucht:** γ > 0 in jeder Stadt (wie im Original, S. 1512). f_i stetig (lokal Lipschitz für die Eindeutigkeit der Lösung), streng steigend, f_i(0) = 0. g_ij wie (S) in [S], also steigend und g(y)/y fallend, lokal Lipschitz, mit endlicher Steigung in 0. Beides folgt aus (H). f und g müssen nicht differenzierbar sein.

**Die zwei Bedingungen an die Raten einer Stadt mit δ > 0.** Sei ρ die kleinere Lösung von (r − ρ)(d − ρ) = γδ. Es ist 0 ≤ ρ < min(r, d).

```
(A)   r > a ,  d > a ,  (r − a)(d − a) ≥ γδ             gleichwertig   ρ ≥ a             folgt aus (6)
(D)   ρ (d − ρ) ≤ a d                                                                      folgt aus  d ≤ 4a
```

- **Gleiche Sterberaten:** Dann ist (r − a)(d − a) = γδ, also ρ = a, und (D) heißt a(d − a) ≤ ad. **Beide gelten immer.**
- *(A) aus (6):* r − a ≥ γ und d − a ≥ δ. *(D) aus d ≤ 4a:* ρ(d − ρ) ≤ d²/4.
- Städte mit δ = 0 brauchen weder (A) noch (D).

**Satz.** Sei R0 > 1 und W irreduzibel.
1. Sterben in jeder Stadt Empfängliche, Infizierte und Immune gleich schnell, dann läuft jeder Verlauf mit Infizierten in das eine endemische Gleichgewicht, und es ist stabil. Erlaubt sind auch Städte mit a = 0, γ, δ > 0 und x + y + z = 1.
2. Bei verschiedenen positiven Sterberaten gilt dasselbe, wenn jede Stadt mit δ > 0 (A) und (D) erfüllt.

## 3. Beweis

`*` ist das Gleichgewicht, J* = r y*, h(q) = q − 1 − ln q ≥ 0. Je Stadt

```
v = y/y* ,   φ = F/F*  mit  F = Σ_j W_ij g_ij(y_j) ,   w = f(x*)/f(x) ,   θ = 1 − w ,   ξ = x − x* ,   I = a(1 − x) + δz  (Zufluss zu x) .
```

θ ist streng steigend in x, θ(x*) = 0, θ < 1. Es ist J = J* φ/w und im Gleichgewicht I = J*. Setze (δ > 0)

```
λ = δ/(d − ρ) ,    m = x + y + λz ,    K = (d − ρ)/(r + d − ρ)  in (0, 1) ,    b = a r d/( ρ (r + d − ρ) ) > 0 .
```

Für a = 0 ist ρ = 0, dort steht a/ρ für 1. Für δ = 0 setze K = 0, b = a, und alles mit m entfällt.

**Schritt 1, die Größe m.** Aus γλ = r − ρ folgt

```
m' = a(1 − x) − ρ(m − x) .                                                                                          (1)
```

*ρ = a:* m' = a(1 − m), also m → 1 = m*. *ρ > a:* Sei η = x* + ρ(m − m*)/(ρ − a). Dann ist **η' = ρ(x − η)**, η läuft also x hinterher.

**Schritt 2, die Funktion.** Sei P(s) = ∫_{x*}^{s} θ(t) dt ≥ 0 und

```
V = Σ_i c_i [ (1 − K) P(x) + G(y) + κ P(η) ] ,        κ = K r (ρ − a)/ρ² ≥ 0        (κ = 0 bei ρ = a) .
```

c > 0 ist so gewählt, dass c_i J_i* α_ij gleiche Zeilen- und Spaltensummen hat, α_ij = Anteil von Stadt j an F_i*. η kann ≤ 0 werden, dort ist f nicht erklärt. Darum ersetzt man θ unterhalb von x_u durch die Konstante θ(x_u).
Dabei ist x_u > 0 das kleinere von x* und dem kleinsten x, das der betrachtete Verlauf annimmt. Längs des Verlaufs ändert das θ(x) nicht. θ bleibt monoton steigend mit θ(x*) = 0, also bleibt P ≥ 0, und nur das wird für P(η) benutzt.

**Schritt 3, die Schlüsselrechnung.** Aus δ(z − z*) = (d − ρ)[ (m − m*) − ξ − y*(v − 1) ] und (1 − K)(d − ρ) = K r folgt

```
(I − J*) − K (I − J* v) + κρ (x − η) = − b ξ .                                                                          (2)
```

Bei ρ = a gilt (2) mit κ = 0, sobald m = 1 ist. *Rechnung:* Die Glieder mit v − 1 heben sich auf, es bleibt −(1 − K)aξ + Kr[(m − m*) − ξ], und m − m* − ξ = ((ρ − a)/ρ)(η − x) − (a/ρ)ξ. (Exakt symbolisch in `identity.py`.)

**Schritt 4, V'.** Eine Stadt trägt (1 − K)θ(I − J) + (1 − 1/v)(J − J*v) + κρθ(η)(x − η) bei. Sei **π = 1 − Kvθ**. Ist π > 0, dann ergibt Einsetzen von J = J*φ/w

```
(1 − K)θ(I − J) + (1 − 1/v)(J − J*v)  =  J*[ h(φ) − h(v) − h( φπ/(vw) ) + h(π) − h(w) ] + θ[ (I − J*) − K(I − J*v) ] .
```

*Rechnung:* Der Faktor von φ ist 1 − π/(vw). Dann φ(1 − q) = h(φ) − h(φq) − ln q mit q = π/(vw), ferner −ln π = h(π) + Kvθ und ln w = −h(w) − θ. Mit (2) wird daraus

```
V' = Σ_i c_i J_i* [ h(φ_i) − h(v_i) ]
     − Σ_i c_i { J* h( φπ/(vw) )  +  J*[ h(w) − h(π) ] + bθξ  +  κρ (θ(x) − θ(η))(x − η) } .                                 (3)
```

*Erste Zeile ≤ 0:* Nach [S], Ungleichung (1), ist h(φ_i) ≤ Σ_j α_ij h(v_j), der Rest folgt aus den Zeilen- und Spaltensummen. *Letztes Glied ≥ 0,* weil θ steigt. Zu zeigen bleibt

```
Q := J*[ h(w) − h(π) ] + bθξ  ≥ 0 ,   mit Gleichheit nur bei x = x* ,      für  0 ≤ x ,  0 < y ≤ 1 − x .                     (4)
```

**Schritt 5, Beweis von (4).** Für b und K gilt b(1 − x*) = r y* und K(1 − x*)/y* = ρ(d − ρ)/(ad) (aus rd − γδ = ρ(r + d − ρ) und a(1 − x*) = J*(1 − γδ/(rd))). **(D) heißt also genau K(1 − x*) ≤ y\*.** Für a = 0 steht rechts (d − ρ)/d = 1.

- *x > x\*:* Kv ≤ K(1 − x)/y* ≤ K(1 − x*)/y* ≤ 1. Also 1 > π = 1 − Kvθ ≥ 1 − θ = w > 0. h fällt auf (0, 1), also h(π) ≤ h(w), und bθξ > 0.
- *x < x\*, Kv ≤ 1:* Mit θ = −t ist 1 < π = 1 + Kvt ≤ 1 + t = w, wieder h(π) ≤ h(w) und bθξ > 0.
- *x < x\*, Kv > 1:* Wegen 0 ≤ h' < 1 auf [1, ∞) ist h(π) − h(w) < t(Kv − 1). Es genügt J*(Kv − 1) ≤ b(x* − x), und wegen y ≤ 1 − x genügt r[K(1 − x) − y*] ≤ b(x* − x). Beide Seiten sind linear in x. Bei x = x* ist das (D).
  Bei x = 0 heißt es K ≤ y* + y* x*/(1 − x*) = y*/(1 − x*), also wieder (D).
- *x = x\*:* θ = 0, Q = 0. ∎

Für δ = 0 ist K = 0, π = 1, und (4) ist klar. In allen Fällen ist π > 0.

**Schritt 6, Schluss.** Wie [S], 6b, hier vollständig. Alle Größen bleiben ≥ 0 und beschränkt. Sei Ω die Menge der Häufungspunkte eines Verlaufs mit Infizierten.

- *Auf Ω ist y ≤ 1 − x:* Für ρ ≥ a und m ≥ x gibt (1) m' ≤ a(1 − m), also m ≤ 1 auf Ω und y ≤ m − x. Bei ρ = a > 0 ist dort m = 1, bei a = 0 ist immer m = 1. (Bei δ = 0 wird das nicht gebraucht.)
- *(i)* Ω enthält einen Punkt mit y ≠ 0. Sonst bestünde Ω nur aus x = 1, y = z = 0, und dort wächst bei R0 > 1 die Summe Σℓ_i y_i, ℓ der linke Perron-Vektor.
- *(ii)* Der Verlauf in Ω durch diesen Punkt hat nach kurzer Zeit x, y > 0 in jeder Stadt. Ab dann ist V endlich, V ≥ 0, V' ≤ 0, also bleibt y von 0 weg, und x bleibt es, weil x' > 0 für kleines x (f(0) = 0, und a + δz bleibt über einer positiven Schranke).
  Er läuft nach LaSalle gegen eine invariante Menge mit V' = 0. Nach (4) ist dort x = x* in jeder Stadt, also w = π = 1, und h(φ/v) = 0 gibt φ = v. Dann ist y' = J*(φ − v) = 0. Aus x' = 0 folgt δ(z − z*) = J*(v − 1). Für δ = 0 ist v = 1, und z geht gegen z*.
  Für δ > 0 ist z konstant, also γy*(v − 1) = d(z − z*) = (rd/δ) y*(v − 1). Wegen rd > γδ folgt v = 1, z = z* (für a = 0 siehe unten). Das Gleichgewicht liegt also in Ω.
- *(iii)* Das Gleichgewicht ist stabil. Nahe bei ihm ist Kv < 1, (4) gilt dort ohne die Schranke y ≤ 1 − x. Sei M die Menge der Zustände mit m = 1 in allen Städten mit ρ = a. Auf M hat V ein strenges Minimum im Gleichgewicht
  (P wächst nach beiden Seiten, weil f streng steigt, und m legt z fest; z in Städten mit δ = 0 zunächst weggelassen), und nahe dabei ist V' ≤ 0. Also ist es auf M stabil. Es ist dort auch **anziehend**: Ein ganzer Verlauf in der Nähe mit V' = 0 ist nach der Rechnung
  in (ii) das Gleichgewicht, der Rest ist LaSalle. Außerhalb von M klingt m − 1 in Städten mit ρ = a > 0 für sich allein exponentiell ab (m' = a(1 − m)), und z hängt bei δ = 0 nur nach (z' = γy − dz). Nach dem Standardsatz über hintereinandergeschaltete Systeme,
  der genau „stabil und anziehend“ in jedem Teil verlangt, ist das Gleichgewicht im ganzen System stabil und anziehend.
- Aus (ii) und (iii) folgt Ω = {Gleichgewicht}. ∎

Geschlossene Städte (a = 0): x + y + z = 1, K = δ/(r + δ), b = rd/(r + d) mit r = γ, d = δ. Existenz und Eindeutigkeit des Gleichgewichts wie in [S], 6b (a), mit T = 1/γ + 1/δ. In (i) bleibt auf y = 0 nur z = 0, x = 1. In (ii) gibt x = x*, y, z konstant und z' = 0 wieder z = (γ/δ)y, mit x + y + z = 1 also y = y*.

## 4. Wo (D) gebraucht wird und wie es weitergehen könnte

- (D) geht nur in Schritt 5 ein, dort zweimal: Bei x > x* verhindert es Kv > 1, bei x < x* begrenzt es den Schaden, wenn Kv > 1 ist. Beides betrifft nur Zustände mit sehr vielen Infizierten. Nahe am Gleichgewicht ist (4) immer richtig.
- Ohne (D) reicht **diese** Funktion nicht: `check_v.py notD` findet in gut der Hälfte der Netze Zustände mit V' > 0. Über die Aussage selbst sagt das nichts.
- Für f(S) = S leistet `hauptsatz/SATZ.md` den ganzen Fall (6), mit einem Glied G(z). Für flache f kann ein festes Glied in z nicht gehen (`versuche/allgemeines-f.md`). Gesucht ist also eine Funktion zwischen beiden.
- Schon eine einzige Stadt mit (6), aber ohne (D), wäre ein Fortschritt für diese Methode.

## 5. Nachgerechnet

Programme vom selben Verfasser wie der Beweis. `sh run_all.sh`, etwa zwei Minuten, Ausgaben in `results/`. Gleitkomma ist ein Hinweis, kein Beleg.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `identity.py` | exakt symbolisch: (1), (2), die beiden Formeln für b und K in Schritt 5. Dazu Formel (3) je Stadt mit 50 Stellen, 2.000 Fälle, auch δ = 0 | stimmen | falsche Gewichte fallen auf |
| `check_v.py closed`, `equal` | V' direkt aus dem Modell, 1 bis 4 Städte, f = x^p, x/(1 + cx), steile Stufen, je Netz gezielte Suche nach dem größten Wert | 0 von 6.109 Netzen > 0 | halbiertes K: 626 von 1.963 > 0 |
| `check_v.py D` | dasselbe bei verschiedenen Sterberaten mit (6) und (D) | 0 von 3.007 > 0 | ohne (D): 807 von 1.446 > 0 |
| `simulate.py notD` | Verläufe mit (6), ohne (D), auch Ringe mit umlaufender Welle | 202 von 207 im Gleichgewicht, 4 abgebrochen, 1 noch unterwegs | überproportionale Ansteckung: 87 Läufe, 53 abgebrochen. Von den 34 beendeten waren 19 im Gleichgewicht, 15 nicht |
| `simulate.py not6` | Verläufe, in denen (A) verletzt ist | 327 von 335 im Gleichgewicht, 7 abgebrochen, 1 noch unterwegs | dieselbe |

„Unterwegs“: Der Abstand war bis zum Ende gefallen (0,25 auf 0,02), die Rechenzeit reichte nicht. „Abgebrochen“: Zeitgrenze oder Fehler des Lösers bei sehr steilem f. Über diese Läufe weiß ich nichts.
Instabile Gleichgewichte sind schon durch [S], Satz 5(a), ausgeschlossen, darum gibt es hier keine Eigenwertsuche.

**Hier nicht numerisch geprüft:** Städte mit (A), aber ohne (6), und bei δ = 0 das Vorzeichen in (4). Der Prüfer hat beides mit eigenen Programmen nachgeholt, ohne Widerspruch (`pruefungen/pr-089.md`, Abschnitt 6).

## 6. Was bekannt ist

- **Seit 2015:** Zwei weitere Websuchen und die vier bei Semantic Scholar gelisteten zitierenden Arbeiten (Titel und Abstracts, 22.12.2026) ergaben keine Antwort auf Remark 3. Das ist dünn. MathSciNet, zbMATH und Google Scholar sind nicht durchsucht.
- **Luo, Zhang, Teng, Zheng 2021**, seit 24.12.2026 im Volltext gelesen (`literatur/2026-12-24_luo-2021-volltext.md`): Modell mit Latenzzeit. Die Konvergenz bei R0 > 1 steht dort nur für dauerhafte Immunität. Teng ist Mitautor beider Arbeiten.
- **Eine Stadt: Tang, Teng, Abdurahman 2017** (Bull. Malays. Math. Sci. Soc. 40, 237–258, doi 10.1007/s40840-016-0315-5) [Volltext]. Modell mit βf(S)g(I), drei Sterberaten und Impfung mit Rate η. Einzelheiten in `literatur/2026-12-22_volltexte-li-tang.md`.
  - *f(S) = S, Corollary 3.1:* globale Stabilität für R0 ≤ 1 und R0 > 1, wenn (d₁ + d₃)γ > (d₂ + d₃)η ist. Ohne Impfung ist das immer erfüllt. Der Beweis braucht δ > 0. (6) wird **nicht** verlangt, (A) und (D) auch nicht. Für eine Stadt mit f(S) = S ist dieser Fall also bekannt.
  - *Allgemeines f, Theorem 3.2:* nur unter einer Bedingung (H₃) an die Steigungen von f. Sie schließt aus, dass f irgendwo beliebig flach wird [eigene Überlegung]. Teil 1 hier kommt bei gleichen Sterberaten und ohne Impfung ohne (H₃) aus.
  - *Dort als offen genannt* (Remark 3.9 und S. 20): ob (H₁), also nur Monotonie von f, g und I/g, für das ganze Modell reicht. Der Satz hier beantwortet das für eine Stadt **nur** bei R0 > 1, ohne Impfung und unter (A) und (D). Bei gleichen Sterberaten ist das für eine Stadt nichts Neues, siehe den nächsten Punkt.
- **Eine Stadt, gleiche Sterberaten** ist bekannt (Korobeinikov und Maini 2005, siehe [S], Abschnitt 8). Ob die Funktion V ohne Glied für die Immunen irgendwo steht, habe ich nicht gesucht. Sie ist so einfach, dass man damit rechnen muss.

## 7. Schwache Stellen

1. Gelesen haben das nur der Verfasser und ein Prüfer, beide Claude Opus 5.6. Am ehesten nachsehen: Schritt 4 (Umformung mit π), den Fall x < x*, Kv > 1 in Schritt 5, die abgeänderte Funktion θ in Schritt 2 und Schritt 6 (iii).
2. Schritt 6 (iii) benutzt den Satz über hintereinandergeschaltete Systeme, ohne ihn zu beweisen. Ebenso LaSalle und Perron-Frobenius.
3. Teil 2 hängt an (A) und (D). (D) ist eine Bedingung der Methode. Dass sie nötig wäre, ist nicht gezeigt.
4. **Lean:** Teil 1 dürfte billig sein. V hat weniger Glieder als im vorhandenen Beweis mit Geburten, Schritt 5 ist kurz. Neu wären das Integral P und das Gleichgewicht mit f.
