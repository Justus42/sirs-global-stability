# Wie schnell pendelt sich die Infektion ein?

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweise und Rechnungen von Hand, nicht in Lean. Ein Prüfer hat den Stand `07743e5` gelesen
(`pruefungen/pr-055.md`) und die Hauptaussagen bestätigt. Seine Befunde sind danach eingearbeitet. Neu und von ihm **nicht** gelesen ist vor allem die obere Schranke in 5c. Kein Mathematiker hat das gelesen.
Neuheit ist **nicht** belegt. Ein Hauptteil ist bekannt (Abschnitt 7).

## 1. Antwort

Grundmodell aus `ZIEL.md`, beliebig viele Städte, R0 > 1.

1. **Ja, immer exponentiell.** Das Gleichgewicht hat für alle Raten und jedes Netz nur Eigenwerte mit negativem Realteil, es gibt keine Randfälle. In seiner Nähe
   ist die Annäherung also exponentiell. Weil nach dem Hauptsatz (`pruefungen/pr-034.md`) jeder Verlauf mit Infizierten dorthin läuft, gilt das am Ende für jeden.
2. **Ausdrückliche Schranke:** Die Rate ist mindestens min_i min(f_i, δ_i), mit f_i = Ansteckungsdruck im Gleichgewicht. **Das steht schon bei Gatti und Como.**
   Hier kommen dazu: Die Schranke wird angenommen, und f_i lässt sich aus R0, γ, δ und W nach unten abschätzen.
3. **Die Wartezeit davor:** Bei Anfangsanteil Y0 dauert es (1/r) ln(1/Y0) plus höchstens eine Konstante. r ist die Wachstumsrate eines kleinen Ausbruchs. Das ist im führenden Glied genau.
   Eine Schranke für alle Starts zugleich gibt es deshalb nicht, wohl aber eine für alle Starts mit Y0 ≥ η.
4. **Grenzfälle:** Nahe R0 = 1 ist die Rate etwa r, das Einpendeln wird also beliebig langsam. Bei langsamem Immunitätsverlust ist sie proportional zu δ. Schwache Verbindungen
   bremsen die Rate nur, wenn ein Teilnetz für sich genau an der Schwelle liegt. Sonst verlängern sie nur die Wartezeit, und zwar logarithmisch in der Stärke der Verbindung.

| Aussage | Art |
|---|---|
| Satz 1 bis 4, Wellenschranke für eine Stadt, Grenzfälle R0 → 1 und δ → 0 | Beweis von Hand |
| Schwache Verbindungen, kein Teilnetz an der Schwelle (5c): Rate und Wartezeit | Beweis von Hand, obere Schranke der Wartezeit nach der Prüfung ergänzt |
| Stadt genau an der Schwelle (5c, letzter Punkt) | Rechnung in führender Ordnung und Numerik |
| Große Wellen klingen langsamer ab (5d) | **vermutet**: Näherungsrechnung und Numerik |

## 2. Bezeichnungen

`*` ist das Gleichgewicht, f = W y*, τ_i = 1/γ_i + 1/δ_i. Aus den Gleichungen folgt x* = 1/(1 + τf), y* = f x*/γ, z* = f x*/δ und

```
f_i = Φ(f)_i ,   Φ(f)_i = Σ_j W_ij f_j / (γ_j (1 + τ_j f_j)) .                                            (1)
```

- **a\*** ist die Rate: das Negative des größten Realteils aller Eigenwerte der Linearisierung in e = (x*, y*, z*).
- P_ij = x_i* W_ij y_j*/(γ_i y_i*). Das ist nichtnegativ und irreduzibel, alle Zeilensummen sind 1. B > 0 ist der Zeilenvektor mit BP = B.
- r ist der größte Realteil der Eigenwerte von W − diag(γ), r > 0 genau bei R0 > 1. ℓ > 0 ist der linke Eigenvektor dazu.
- Y = Σ_i y_i, Y0 = Y(0). Abstand ist die größte Abweichung eines Anteils.

**Eigenwertgleichung.** Mit der Abweichung ŷ_i = y_i* ν_i und ẑ_i = γ_i ŷ_i/(λ + δ_i) wird die Linearisierung zu

```
[ 1 + λ/γ_i + f_i/γ_i + f_i/(λ + δ_i) ] ν_i = (Pν)_i .                                                    (2)
```

## 3. Sätze zur Rate

**Satz 1 (bekannt, Gatti und Como, Lemma 5 und Beweis von Theorem 3).** a* ≥ min_i min(f_i, δ_i) > 0.

*Beweis.* Sei Re λ = −a mit a < min_i min(f_i, δ_i). In der Stadt mit dem größten |ν_i| hat die rechte Seite von (2) höchstens den Betrag |ν_i|. Der Faktor links hat aber
den Realteil 1 + (f_i − a)/γ_i + f_i(δ_i − a)/|λ + δ_i|² > 1. Also ν = 0, dann auch ẑ = 0. ∎

**Zweiter Weg über V, ohne Eigenwerte.** Nahe e ist mit x = x*(1+σ), y = y*(1+ν), z = z*(1+ζ) für V = Σ c_i[G(x_i) + G(y_i) + y_i* G(z_i)] aus `erweiterung/SATZ.md`

```
−2V' ≈ Σ_ij β_ij (σ_i + ν_j − ν_i)² + Σ_i D_i [ (1 − x_i*)((ζ_i − σ_i)² + ζ_i²) + x_i* σ_i² ] .
```

Das ist nur null, wenn ζ = σ = 0 ist, und dann folgt ν = 0 aus x + y + z = 1. Also gilt nahe e V' ≤ −κV mit κ > 0. Dass V streng fällt, hätte dafür allein nicht genügt.
Die so gewonnene Rate ist schlecht: Bei einer Stadt fällt κ für δ → 0 wie δ², die wahre Rate wie δ (`limits.py`, Teil 4; `versuche/geschwindigkeit-schranken.md`).

**Satz 2 (f aus W).** Sei w > 0 der Eigenvektor W diag(1/γ) w = R0 w. Dann ist (R0 − 1) w_i / max_j(τ_j w_j) ≤ f_i ≤ (R0 − 1) w_i / min_j(τ_j w_j), und damit

```
a* ≥ min_i min( δ_i , (R0 − 1) w_i / max_j(τ_j w_j) ) .
```

*Beweis.* Φ ist monoton und hat genau einen positiven Fixpunkt. Für s = (R0 − 1)/max(τw) ist 1 + τ_j s w_j ≤ R0, also Φ(sw) ≥ sw. Die Folge Φ(Φ(…sw)) steigt und ist
beschränkt, ihr Grenzwert ist f. Die obere Grenze geht genauso. ∎ Bei lauter positiven W_ij ist w_i/w_j ≥ min_k W_ik/W_jk, dann braucht man außer R0 keinen Eigenvektor.
Bei einer Stadt (und bei gleichen τ_j w_j) stehen links und rechts dieselben Zahlen: f = (R0 − 1)/τ.

**Wie gut ist Satz 1?**

- **Eine Stadt:** λ² + (f + δ)λ + f(γ + δ) = 0 mit f = γδ(R0 − 1)/(γ + δ). Schwingt es, ist a* = (f + δ)/2. Bei f = δ, also **R0 = 2 + δ/γ, gilt Gleichheit: a* = δ.**
- **Netz:** Der Beweis zeigt mehr. Jeder Eigenwert liegt für ein i im Bereich |λ + γ_i + f_i + f_iγ_i/(λ + δ_i)| ≤ γ_i. Den Rand dieses Bereichs kann man nicht verkleinern: Im
  Ring aus n gleichen Städten, die nur die nächste anstecken, hat P die Eigenwerte e^(2πik/n), und für n → ∞ füllen die λ den Rand dicht.
- **Folge:** Ein Netz kann langsamer sein als eine einzelne Stadt mit denselben Raten. Beispiel γ = 1, δ = 0,01, R0 = 1,05: im Ring mit 320 Städten 0,52-mal so schnell.
- Nicht scharf ist Satz 1, wenn f viel kleiner als δ ist (nahe R0 = 1 fehlt bei einer Stadt der Faktor 1 + γ/δ), und bei Städten, die für sich unter der Schwelle liegen.

## 4. Sätze zum ganzen Verlauf

**Satz 3.** Sei R0 > 1 und d > 0 klein genug. T sei die Zeit, ab der der Abstand unter d bleibt. Es gibt Konstanten C, C', abhängig von W, γ, δ und d, sodass
für **jeden** zulässigen Start mit Y0 > 0

```
(1/r) ln(1/Y0) − C'  ≤  T  ≤  (1/r) ln(1/Y0) + C .
```

**Satz 4.** Zu jedem α mit 0 ≤ α < a* gibt es ein C, sodass für jeden zulässigen Start mit Y0 > 0 und alle t ≥ 0

```
Abstand(t) ≤ C · Y0^(−α/r) · e^(−αt) .
```

*Beweis.* L = Σ ℓ_i y_i erfüllt L' = rL − Σ ℓ_i (y_i + z_i)(Wy)_i. Also L' ≤ rL und L' ≥ (r − K m)L mit m = max_i(y_i + z_i) und einer Konstanten K.

*Untere Grenze.* Es ist L ≤ L(0)e^(rt). Nahe e ist L ≥ ℓ·y*/2. Das braucht mindestens die Zeit (1/r) ln(ℓ·y*/(2L(0))).

*Obere Grenze.* (a) Sei L(0) klein. Nach einer festen Zeit t_1 ist z klein (es klingt mit δ ab, Nachschub kommt nur von y), und L ist noch klein. Wähle ε' so klein, dass danach,
solange L ≤ ε' ist, K m ≤ r/2 bleibt. Dann wächst L mindestens mit Rate r/2, erreicht ε' also zu einer Zeit T_2, und davor ist L(t) ≤ ε' e^(−r(T_2−t)/2). Damit ist ∫L bis T_2 beschränkt,
ebenso ∫z ≤ (z(0) + γ∫y)/δ je Stadt, also auch ∫m, alles unabhängig vom Start. Aus ln(ε'/L(0)) ≥ rT_2 − K∫m folgt T_2 ≤ (1/r) ln(1/L(0)) + C.
(b) Die übrigen Starts und die Zustände mit L = ε' liegen in einer kompakten Menge, L ist dort nach unten beschränkt. Jeder läuft nach dem Hauptsatz gegen e, und e ist stabil. Also gibt es eine gemeinsame Zeit, nach der alle in einer gegebenen
Umgebung von e sind und bleiben. Das gibt Satz 3. (c) In einer kleinen Umgebung von e fällt der Abstand nach Satz 1 wie Ce^(−αt) (Linearisierung). Mit T aus Satz 3 folgt Satz 4. ∎

**Was fehlt:** C ist nicht ausdrücklich, Schritt (b) nutzt nur Kompaktheit. Der Hauptsatz (Konvergenz) geht als bewiesen ein.

## 5. Grenzfälle

**a) R0 → 1.** Hält man γ, δ und die Form von W fest und lässt den Faktor vor W gegen die Schwelle laufen, dann ist **a* = r(1 + o(1))**, bei einer Stadt r = γ(R0 − 1).
*Beweis.* An der Schwelle ist 0 einfacher Eigenwert von W − diag(γ), die übrigen Eigenwerte und −δ_i bleiben links. Multipliziert man (2) mit B und nimmt nur die erste Ordnung, folgt
λ Σ B_i/γ_i = −Σ B_i τ_i f_i. In führender Ordnung ist B_i = ℓ_i γ_i y_i* und f_i = γ_i y_i*, also λ Σ ℓ_i y_i* = −Σ ℓ_i τ_i f_i². Aus der Gleichgewichtsbedingung, mit ℓ multipliziert, folgt
r Σ ℓ_i y_i* = Σ ℓ_i (1 − x_i*) f_i, und das ist in führender Ordnung ebenfalls Σ ℓ_i τ_i f_i². ∎ Numerik: a*/r = 1,0005 oder näher an 1 bei R0 − 1 = 0,0001.

**b) Langsamer Immunitätsverlust.** Sei δ_i = εd_i, ε → 0. Dann ist f_i ≈ εφ_i mit φ_i = Σ_j W_ij φ_j/(γ_j(1 + φ_j/d_j)). Die 2n Eigenwerte zerfallen in n − 1 mit Realteil der Ordnung 1, n − 1 der
Ordnung ε mit Rate in führender Ordnung mindestens ε min_i d_i (für festes ε sichert Satz 1 nur min(f_i, δ_i)), und **ein schwingendes Paar** −ερ ± i√ε Ω mit

```
Ω² = Σ B_i φ_i / N ,   N = Σ B_i/γ_i ,   h_i = Ω/γ_i − φ_i/Ω ,   (I − P)u = h ,
ρ  = ½ [ Σ B_i φ_i/γ_i / N  +  Σ B_i φ_i d_i / Σ B_i φ_i  +  Σ B_i h_i u_i / N ] .
```

Die Rate ist also **proportional zu ε**, die Kreisfrequenz des Paars zu √ε. Bis sich das Paar halbiert, vergehen also etwa ln 2 · Ω/(2πρ√ε) Wellen. Der dritte Term ist nie negativ: Er ist
½ Σ B_iP_ij(u_i − u_j)²/N. Ungleiche Städte dämpfen das Paar gegenüber den gewichteten Mittelwerten zusätzlich. Bei einer Stadt ist ρ = dR0/2.
*Beweis.* Setze λ = i√εΩ − ερ in (2) und multipliziere mit B. Ordnung √ε gibt Ω, Ordnung ε gibt ρ, wobei ν = 1 − i√ε u bis auf höhere Glieder ist. Für λ = εl wird (2) zu
(I − P + diag(φ/(l + d)))ν = 0, und für Re l > −min d ist die Matrix regulär. Es gibt n − 1 Lösungen l: In det((I − P)·diag(l + d) + diag(φ))
hat l^n den Faktor det(I − P) = 0 und l^(n−1) den Faktor Σ φ_i·adj(I − P)_ii > 0. ∎ Numerik für n = 1 bis 5: Gesetz und Eigenwerte stimmen auf fünf Stellen.

**c) Schwach verbundene Städte.** W = W_0 + εC mit C ≥ 0. W_0 besteht aus irreduziblen Blöcken ohne jede Verbindung untereinander, auch keine einseitige. Für ε > 0 ist W irreduzibel. Mindestens ein Block liegt über
der Schwelle. r_b ist r für den Block b.

- **Kein Block genau an der Schwelle:** Die Rate geht gegen die kleinste Rate der einzelnen Blöcke. Unter der Schwelle ist das min(−r_b, δ). Sie bricht **nicht** ein.
  *Beweis.* Jeder Grenzwert von f ist Fixpunkt von (1) mit W_0. In Blöcken über der Schwelle ist er wegen Φ ≥ Φ_0 mindestens der positive, also dieser. In den anderen ist er 0. Eigenwerte sind stetig. ∎
- **Die Wartezeit wächst logarithmisch**, wenn kein Block genau an der Schwelle liegt. Für einen festen Start mit Infizierten und kleine ε gibt es eine Konstante K (abhängig vom Start, nicht von ε) mit T ≤ K ln(1/ε) + K. Ist
  anfangs ein Block b über der Schwelle ganz ohne Infizierte, dann ist außerdem T ≥ (1/r_b) ln(1/ε) − K.
  *Beweis, untere Schranke.* ℓ_b·y wächst dort höchstens nach L' ≤ r_b L + Kε, also L ≤ Kε e^(r_b t)/r_b. *Obere Schranke.* K steht für verschiedene Konstanten, die nicht von ε abhängen.
  (i) Nach kurzer Zeit ist x in jeder Stadt nach unten beschränkt. Innerhalb eines Blocks erreicht die Infektion in fester Zeit alle Städte, über eine Verbindung aus C kommt mindestens ein Anteil der Größe ε weiter.
  Nach fester Zeit ist also y_i ≥ ε^n/K in jeder Stadt.
  (ii) In einem Block über der Schwelle ist L_b' ≥ (r_b − K m_b)L_b, denn der Zufluss von außen ist ≥ 0. Wie in Satz 3(a) wächst L_b nach fester Zeit mindestens mit Rate r_b/2, solange L_b ≤ ε' ist. Es erreicht ε' also nach höchstens K ln(1/ε) + K.
  (iii) Ab dann folgt der Block seiner eigenen Gleichung bis auf eine Störung ≤ Kε. Ohne Störung käme er nach dem Hauptsatz in fester Zeit in eine kleine Umgebung seines Gleichgewichts (Kompaktheit wie in Satz 3(b)).
  Weil dieses exponentiell stabil ist, kommt er für kleine ε auch mit Störung hinein und bleibt dort.
  (iv) In Blöcken unter der Schwelle ist y' ≤ (W_0 − diag(γ))y + Kε je Stadt, also y und danach z höchstens K(e^(−t/K) + ε). Nach dem vorigen Punkt liegt e nahe bei diesen Blockgleichgewichten. ∎
  **Die Steigung ist nicht allgemein 1/r_b.** Numerik: 1,0000/r_b bei direkter Verbindung (`settle.py`), das Doppelte auf dem Weg über eine Stadt unter der Schwelle (`pruefungen/pr-055.md`).
- **Eine Stadt für sich genau an der Schwelle** (W_kk = γ_k) mit Zufluss εg von außen: Dann ist die Rate etwa **2γ_k √(τ_k ε g)**, also klein wie √ε. Führende Ordnung, Numerik 1,0003 bei ε = 10^(−8).

**d) Große Wellen, eine Stadt, δ → 0 (vermutet).** Satz 1 beschreibt kleine Schwankungen. Nach einem Ausbruch sind die Wellen groß: kurze Spitzen, dazwischen wächst x gleichmäßig nach. Im Mittel
ist die quadratische Abweichung von x dann S²/3 statt S²/2 (S = größte Abweichung). Mit V ≈ x*σ²/2 und V' ≈ −δσ² folgt für die Schwankung von x die Rate **δR0/3 statt δR0/2**. Aus
V ~ 1 am Anfang und V ~ δ beim Übergang zu kleinen Wellen folgt eine Gesamtdauer von etwa **(3/2) ln(γ/δ)/(δR0)**. Dieselbe Rate δR0/3 ergibt die Entwicklung der Eintritts-Austritts-Formel
aus arXiv 2002.00354 zusammen mit der SIR-Endgröße. Numerik für R0 = 1,5, 3 und 6 bis δ/γ = 10^(−5): Steigung 1,42 bis 1,67, bei den kleinsten δ 1,51 bis 1,54. Kein Beweis.

## 6. In verständlichen Größen

**Rechenbeispiel, keine medizinische Aussage.** Eine Stadt, im Mittel 7 Tage ansteckend. Je Feld: Tage, bis sich eine kleine Schwankung halbiert / Tage je Welle / Wellen bis zur Halbierung.

| Mittlere Immunität | R0 = 1,5 | R0 = 2 | R0 = 3 | R0 = 5 |
|---|---|---|---|---|
| 3 Monate | 86 / 234 / 0,37 | 65 / 165 / 0,40 | 44 / 117 / 0,38 | 27 / 84 / 0,32 |
| 1 Jahr | 339 / 454 / 0,75 | 255 / 321 / 0,80 | 171 / 227 / 0,75 | 103 / 161 / 0,64 |
| 10 Jahre | 3375 / 1422 / 2,37 | 2532 / 1005 / 2,52 | 1689 / 711 / 2,38 | 1014 / 503 / 2,02 |

- **Faustformel** bei langer Immunität: Halbierung nach etwa 1,4 · (Dauer der Immunität)/R0. Solange es schwingt, pendelt höheres R0 schneller ein, das gilt für die ganze Tabelle.
  Ohne Schwingung kehrt es sich um: Bei 1 Jahr Immunität wird es ab etwa R0 = 216 wieder langsamer, bei 3 Monaten ab etwa R0 = 59.
- **Schranke für eine Stadt:** Bis zur Halbierung vergehen nie mehr als **ln 2/(2π) · √(Dauer der Immunität / Dauer der Ansteckung)** Wellen, der Faktor ist etwa 0,1103. Gleichheit gilt genau bei R0 = 2 + δ/γ.
  *Beweis.* ω²/a*² = 4f(γ + δ)/(f + δ)² − 1 ≤ γ/δ, weil (f + δ)² ≥ 4fδ ist. ∎ **Im Netz gilt sie nicht:** Der Ring mit 80 Städten aus Abschnitt 3 liegt beim Doppelten.
- Große Wellen brauchen nach 5d vermutlich etwa das Anderthalbfache.
- Das Modell kennt keine Jahreszeiten, keinen Zufall und keine Verhaltensänderung, die Immunität endet darin exponentiell verteilt. Echte Wellen folgen daraus nicht.

## 7. Was bekannt ist

[T] in Teilen gelesen, [A] nur Suchauszug. Kurze Suche mit alphaXiv und Websuche, kein MathSciNet, zbMATH oder Google Scholar.

- **Gatti und Como**, arXiv 2604.21065v2 [T]: Satz 1 mit derselben Schranke η (Lemma 5, Gleichung (15), und Beweis von Theorem 3(ii). Die Aussage von Theorem 3 nennt die Rate nicht),
  über Schur-Komplement und Gershgorin. Die Bereiche in Abschnitt 3 folgen schon aus ihren Gershgorin-Kreisen. Auch die Fixpunktform (1) steht dort (Lemma 3), und der Beweis von Satz 2 ist die ausgerechnete Fassung eines
  Schritts aus Theorem 1(ii).
- **G. Gatti**, Masterarbeit, Politecnico di Torino, März 2026, webthesis.biblio.polito.it/39318 [T, für den Prüfer nicht erreichbar]: dieselbe Schranke, Abschnitt 4.5 leitet daraus lokale exponentielle Annäherung ab. Die Abschätzung
  (4.69) hat als Vorfaktor die Anfangsabweichung selbst. Mit Vorfaktor 1 gilt das nach unserer Rechnung nicht: Bei einer Stadt mit γ = 1, R0 = 3, δ = 0,03 braucht man 3,9 (`examples.py`).
- **Eine Stadt:** Eigenwerte, Halbwertszeit und Wellenlänge bei F. Nill, arXiv 2211.09005 [T], Gleichungen (4.4) und (4.5), zurückgeführt auf Hethcote (1973 bis 1989, ungelesen).
  Frequenz ~ √δ bei Marenduzzo u. a., arXiv 2504.00670 [T]. Die Schranke für die Zahl der Wellen fand ich dort nicht, sie folgt aber in einer Zeile.
- **Große Wellen bei δ → 0:** Jardón-Kojakhmetov, Kuehn, Pugliese, Sensi, arXiv 2002.00354 [T], beschreiben den Verlauf Welle für Welle. Den Faktor 3/2 fand ich in den gelesenen Teilen nicht.
- **Standardtechnik:** Annäherung über Linearisierung, ln(1/Y0)/r beim Verlassen eines Sattels, a* ≈ r an der Schwelle (Austausch der Stabilität), Störungsrechnung für einfache Eigenwerte.
- **Nicht gefunden**, was nicht „neu“ heißt: Satz 2 als ausdrückliche Schranke, das Gesetz in 5b für Netze, die √ε-Regel in 5c.

## 8. Nachrechnung

`sh run_all.sh`, etwa eine halbe Minute, Ausgaben in `results/`. Hinweise, keine Belege, vom selben Verfasser wie die Beweise.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `spectrum.py` | Satz 1, Satz 2 und die Bereiche an 20.000 Netzen mit 1 bis 6 Städten; Ring | keine Verletzung, kleinstes a*/Schranke 1,000004 | zwei falsche Schranken fallen in 14.726 und 9.566 Fällen auf |
| `limits.py` | Grenzfälle 5a bis 5c, Rate aus V allein | Gesetze stimmen | – |
| `settle.py` | Satz 3 (Steigung 1/r), Rate am Verlauf, 5c, 5d | Steigung 1,0000 bei kleinen Y0. Rate am Verlauf auf 7 % genau (schwingt, kurzes Zeitfenster) | – |
| `examples.py` | Tabelle, Wellenschranke an 200.000 Fällen | keine Verletzung | Ring verletzt sie |

Beim Vergleich „Netz gegen Städte allein mit demselben f“ waren 1.497 von 20.000 Netzen langsamer als jede ihrer Städte und 482 schneller als jede.

## 9. Schwache Stellen

1. Am wenigsten gesichert ist die obere Schranke der Wartezeit in 5c. Sie kam nach der Prüfung dazu.
2. Die Konstanten in Satz 3 und 4 sind nicht ausdrücklich. Bei kleinem δ können sie groß sein, 5d zeigt die Größenordnung für eine Stadt.
3. 5a bis 5c sind Grenzaussagen ohne Fehlerschranke.
4. Nur das Grundmodell. Mit Geburten geht Satz 1 wohl genauso (δ + μ statt δ), nicht ausgearbeitet. Latenzzeit ist offen.

## 10. Lohnt sich Lean?

- **Satz 1 und 2, Wellenschranke für eine Stadt:** ja, falls gewünscht, geringer Aufwand. Nur endliche Summen und ein Maximum. Satz 1 ist aber bekannt.
- **Exponentielle Annäherung für jeden Start (Satz 4 ohne ausdrückliche Rate):** mittlerer Aufwand. Am einfachsten über V' ≤ −κV nahe e, dann braucht man keine Theorie der Linearisierung.
- **Satz 3 und 4 mit genauer Rate:** hoher Aufwand. **Grenzfälle:** nein.

Für die Einreichung wäre höchstens der Zusatz „und zwar exponentiell“ ein Gewinn. Er ist Folge des Hauptsatzes, kein eigenständiges Ergebnis.
