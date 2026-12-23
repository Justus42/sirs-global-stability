# Gegenbeispiel: Bei beliebigen Sterberaten pendelt sich nicht jede Infektion ein

Stand 23.12.2026, Claude Opus 5.6. Status: **behauptet**. Von keiner anderen Sitzung geprüft, nicht in Lean, kein Mathematiker hat das gelesen. Neuheit: **unbekannt**, nicht gesucht.
Baut auf `../SATZ.md` (**[O]**) und `../DOPPELT.md` auf. Modell und Bezeichnungen wie dort, ohne Impfung (ν = 0), g(y) = y.

## 1. Ergebnis

Offen war (`../SATZ.md`, Abschnitt 1, letzte Zeile): R0 > 1, beliebige positive Sterberaten, mehrere Städte. Läuft jede Lösung mit Infektion ins Gleichgewicht mit Infektion? Die Antwort ist nach dieser Rechnung **nein**.

**Satz G.** Es gibt ein irreduzibles Netz aus 400 offenen Städten mit lauter positiven Raten (μS, μI, μR, γ, δ > 0) und R0 > 1, in dem eine positive, periodische, nicht konstante Lösung existiert. Diese Lösung läuft nicht ins Gleichgewicht.

Das Netz ist ein Ring aus 200 gleichen Paaren (M, C). Jede Stadt wird nur von ihrer Vorgängerin angesteckt. Eine Welle läuft im Ring um. Die Raten stehen in Abschnitt 3 als Formeln in einer Zahl ε. Der Satz gilt für **alle genügend kleinen ε. Ab welchem ε, ist nicht ausgerechnet.**

| Teil | Wie gestützt |
|---|---|
| Welle im Grenzmodell (ε = 0) | rechnergestützter Beweis mit Fehlerschranken, `limit_proof.py`, Abschnitt 4 |
| Die Welle bleibt für kleine ε > 0 | Beweis von Hand, Abschnitt 5, ohne Zahl für ε |
| Beispiele mit **festen** Raten (ε = 10⁻⁶; mildere Raten mit 400 Paaren) | **Numerik, kein Beweis**, Abschnitt 6 |

Nach Abschnitt 4 des Protokolls ist das noch **kein geprüftes Gegenbeispiel**. Dazu fehlen exakte Raten samt strengem Nachweis und ein zweites, unabhängig geschriebenes Programm.

**Was nicht widerlegt ist.**
- Die Vermutung von Gatti und Como: Dort sterben und kommen keine Menschen dazu.
- Der Hauptsatz und Satz 3 und 4 (Bedingungen (K), (B), (Z)): Dort muss **jede** Stadt eine Bedingung erfüllen. Die Städte C erfüllen alle drei, die Städte M **keine** (Zahlen in Abschnitt 6).
- Satz 2: Das Gleichgewicht ist trotzdem stabil. Kleine Störungen klingen ab, nur große Wellen nicht.

In den Städten M sterben Empfängliche in den gerechneten Beispielen über eine Million Mal so schnell wie Infizierte und Immune. Medizinisch kommt das nicht vor.

## 2. Umrechnung

In einer Stadt sei p = x/x\*, v = y/y\*, u = z/z\*, φ = F/F\* (Ansteckungsdruck durch seinen Wert im Gleichgewicht), r = γ + μI, e = δ + μR, A = μS, B = δz\*/x\*. Dann ist das Modell genau

```
p' = A(1 − p) − F*(pφ − 1) + B(u − 1) ,     v' = r(pφ − v) ,     u' = e(v − u) .                      (1)
```

Im Gleichgewicht gilt B = F\*γδ/(re) < F\* und 1/x\* = 1 + (F\* − B)/A. Umgekehrt gehören zu A, r, e > 0 und 0 < B < F\* immer positive Raten: Man wählt γ < r und δ < e mit γδ = reB/F\*.
Im Ring ist φ der Stadt gleich v der Vorgängerin. Die Gewichte sind W = F\*r'/(F\*' x\*'), gestrichene Größen gehören zur Vorgängerin. Weil es ein Gleichgewicht mit Infektion gibt, ist R0 > 1 (R0² = 1/(x\*_M x\*_C)).

Zu φ > 0 mit Periode 1 hat (1) genau eine Lösung mit Periode 1, und sie ist positiv: Das System ist linear, die Einträge neben der Diagonale sind ≥ 0, der Zufluss A + F\* − B ist positiv, und ohne Zufluss fällt x\*p + y\*v + z\*u mit mindestens der Rate min(μS, μI, μR).

**Welle.** Sei n die Zahl der Paare. Paar j verhalte sich wie Paar 0, um j/n Perioden verspätet. Dann genügt ein Paar: φ kommt in M hinein, heraus kommt v_M, das geht in C hinein, heraus kommt v_C, und verlangt wird φ(t) = v_C(t + 1/n).

## 3. Raten

m = 39,9 = 399/10, c = 0,5694 = 5694/10000, n = 200, ε > 0 klein. κ₁ = √(1 − 2mε²).

| | A = μS | F\* | B | r | e | Raten |
|---|---|---|---|---|---|---|
| **M** | 1/ε | 1/(2mε²) | F\* − 1 | 1/ε | 1/ε | γ = δ = κ₁/ε, μI = μR = (1 − κ₁)/ε |
| **C** | ε² | c + ε | ε | 1/ε | 1 | γ = μI = 1/(2ε), δ = 2ε/(c + ε), μR = 1 − δ |

x\*_M = 1/(1 + ε), x\*_C = ε²/(ε² + c). In M ist μI ≈ mε, also sehr klein gegen μS = 1/ε.

**Grenzmodell für ε → 0:**

```
M:  v' = m(1 − v/φ) ;            C:  R' = c(1 − φR) ,  Ausgang φR .                                   (2)
```

M ist träge nach oben: v steigt höchstens mit m, fällt aber schnell, wenn φ klein wird. C teilt den Eingang durch ein laufendes Mittel. M erhält das Mittel von 1/v, C das Mittel von v auf 1. Kein gemeinsames Maß sinkt in beiden, deshalb kann eine Welle bestehen.

## 4. Die Welle im Grenzmodell

Unbekannt sind a, v, P (Periode 1) und die wahre Periode λ. Mit (Sf)(t) = f(t + 1/n) seien

```
a' = λm a (S(Pa) − a) ,     v' = λm (1 − S(Pa) v) ,     P' = λc P (v − P) .                           (3)
```

*Eine Lösung von (3) mit a, P, λ > 0 ist eine Welle für (2):* Für w = av − 1 folgt w' = −λm a w, und weil w periodisch ist, w = 0. Mit φ = 1/S(Pa) und R = 1/P ist dann v' = λm(1 − v/φ), R' = λc(1 − vR) und φ = S(vR).

**Satz W.** (3) hat für n = 200, m = 399/10, c = 5694/10000 eine Lösung mit a, v, P > 0, nicht konstant, |λ − 1,000046786| < 10⁻⁹. Sie ist nicht entartet: Zusammen mit der Phasenbedingung η(a) = 0 (η ein fester linearer Ausdruck in den Fourier-Koeffizienten von a) hat die Ableitung von (3) dort keinen Kern.

*Beweis (rechnergestützt, Newton-Kantorowitsch).* Raum X: λ ∈ ℂ und die Folgen der Fourier-Koeffizienten von a, v, P in ℓ¹, Norm |λ| + ‖a‖ + 0,3‖v‖ + 10‖P‖. ℓ¹ ist eine Banachalgebra (Faltung), S hat Norm 1. 𝓕(X) = 0 sei (3), linke minus rechte Seite, mit η.
Zur Näherung X̄ (Moden |k| ≤ 700, exakte Gleitkommazahlen) sei 𝒜 die Matrix, die numerisch die Ableitung auf |k| ≤ K umkehrt, und 1/(2πik) für |k| > K. Das Programm berechnet obere Schranken

- Y ≥ ‖𝒜𝓕(X̄)‖. 𝓕(X̄) wird mit ganzen Zahlen auf 140 Binärstellen gerechnet.
- Z₁ ≥ ‖I − 𝒜 D𝓕(X̄)‖, spaltenweise: |k| ≤ K und K < |k| ≤ K + Bandbreite mit Matrizen, größere |k| mit Normen. Rundung der Matrixprodukte: Betrag des Fehlers ≤ g·|𝒜||D𝓕| Eintrag für Eintrag, g = (8·Dimension + 100)·2⁻⁵³ + 2·10⁻¹⁴.
- G(ϱ) ≥ ‖𝒜(D𝓕(X̄ + h) − D𝓕(X̄))‖ für ‖h‖ ≤ ϱ, aus den Normen der Faktoren.

| K | Y | Z₁ | Ergebnis |
|---|---|---|---|
| 700 | 1,02·10⁻¹¹ | 0,5074 | mit ϱ = 2,6·10⁻¹¹: Z₁ + G(ϱ) < 0,51 |
| 800 | 1,03·10⁻¹¹ | 0,3398 | mit ϱ = 1,6·10⁻¹¹: Z₁ + G(ϱ) < 0,35 |
| 700, λ absichtlich um 10⁻⁶ falsch | 1,0·10⁻⁶ | 0,5074 | kein ϱ geht (Kontrolle) |

Ist Y + (Z₁ + G)ϱ ≤ ϱ und Z₁ + G < 1, so ist X ↦ X − 𝒜𝓕(X) auf der Kugel eine Kontraktion. Also gibt es dort genau eine Nullstelle. (𝒜 ist injektiv, weil ‖I − 𝒜D𝓕‖ < 1 auch auf dem endlichen Block gilt.)
Die Näherung gehört zu reellen Funktionen und (3) bleibt beim Konjugieren gleich, also ist die einzige Nullstelle reell. a und P lösen Gleichungen der Form f' = f·(…), haben also keine Nullstelle, und a(0) ≈ 1,165, P(0) ≈ 1,050. Aus av = 1 folgt v > 0. Der erste Koeffizient von a hat Betrag etwa 0,98, die Lösung ist also nicht konstant.
Wegen ‖I − 𝒜D𝓕‖ < 1 an der Nullstelle hat D𝓕 dort keinen Kern. ∎

## 5. Von ε = 0 zu kleinen ε > 0

Alle Raten werden mit λ malgenommen (Periode 1 statt λ). C⁰ sind die stetigen Funktionen mit Periode 1. Für φ > 0 sei V_ε(φ, λ) = v_M und T_ε(φ, λ) = v_C(· + 1/n), für ε = 0 mit (2). Setze

```
Φ_ε(φ, λ) = ( T_ε(φ, λ) ,  λ − η(1/V_ε(φ, λ)) )     auf C⁰ × ℝ .
```

Fixpunkte von Φ_ε sind genau die Wellen (mit fester Phase). (φ\*, λ\*) sei die aus Satz W. U sei eine kleine abgeschlossene Kugel um (φ\*, λ\*) mit c₁ ≤ φ ≤ c₂, c₁ > 0, λ₁ ≤ λ ≤ λ₂, λ₁ > 0. C steht für Zahlen, die nicht von ε und nicht von (φ, λ) ∈ U abhängen.

**Schritt 1, Stadt M: Schranken.** Sei Z = v + (r/F\*)p + κu mit κ = Br/(F\*e) = 1 − 2mε². Aus (1) folgt genau

```
Z' = 2λm [ (1 − p) + ε(1 − v) ] .                                                                     (4)
```

- Mittel über eine Periode: Mittel(p) = 1 + ε(1 − Mittel(v)) ≤ 1 + ε. Aus p' ≥ λ[Bu − (A + F\*c₂)p] folgt B·Mittel(u) ≤ (A + F\*c₂)·Mittel(p), also Mittel(v) = Mittel(u) ≤ C.
- Damit ist Mittel(Z) ≤ C. Wegen Z' ≤ 4λm ist dann Z ≤ C überall, also v, u ≤ C. Wo p am größten ist, ist (A + F\*φ)p = A + F\* − B + Bu, also p ≤ C. Nach (4) ist |Z'| ≤ C.
- u' = λe(v − u) = λe(Z − (r/F\*)p − (1 + κ)u). u folgt also mit Rate ≥ λ/ε dem Wert Z/(1 + κ) + O(ε), und es ist |u − Z/(1 + κ)| ≤ Cε, also auch |v − Z/(1 + κ)| ≤ Cε.

**Schritt 2, Stadt M: Grenzwert.** Sei ε_k → 0, (φ_k, λ_k) ∈ U, λ_k → λ. Nach Schritt 1 und Arzelà-Ascoli gibt es eine Teilfolge mit v_k → v gleichmäßig, Z_k → 2v, p_k → p schwach\* in L^∞. Aus (4): v' = λm(1 − p) fast überall. Aus v_k' = λ_k r(p_kφ_k − v_k) und r → ∞: p_kφ_k → v schwach\*.
- *Untere Schranke:* p_k ≤ p_kφ_k/c₁, also p ≤ v/c₁ und v' ≥ λm(1 − v/c₁). Ein periodisches v erfüllt dann v ≥ c₁. Also ist V_ε ≥ c₁/2 auf U für alle kleinen ε.
- *Konvergiert φ_k gleichmäßig gegen φ,* so ist pφ = v, also v' = λm(1 − v/φ). Diese Gleichung hat nur eine periodische Lösung. Also V_{ε_k}(φ_k, λ_k) → V_0(φ, λ) gleichmäßig, für die ganze Folge.

**Schritt 3, Stadt C.** Der Eingang ist ψ_k = v_{M,k}, zwischen c₁/2 und C. Wo p am größten ist: (A + F\*ψ)p ≤ A + F\* + B·max(u) und max(u) ≤ max(v) ≤ C·max(p). Wegen B → 0 ist p ≤ C, also |p'| ≤ C. v folgt pψ_k mit Rate λ/ε. Weil ψ_k bis auf O(ε) gleichgradig Lipschitz ist, hat v_{C,k} eine gleichmäßig konvergente Teilfolge.
Geht ψ_k → ψ, dann p_k → R mit R' = λc(1 − ψR), eindeutig, und v_{C,k} → ψR.

*Ergebnis:* Für ε_k → 0 und beliebige Punkte X_k ∈ U hat Φ_{ε_k}(X_k) eine konvergente Teilfolge. Aus X_k → X folgt Φ_{ε_k}(X_k) → Φ_0(X). Für festes ε ist Φ_ε auf U stetig und kompakt (die Ableitung von v_C ist beschränkt), ebenso Φ_0.

**Schritt 4, Abbildungsgrad.** I − DΦ_0 hat an (φ\*, λ\*) keinen Kern: Ein Element (h, μ) des Kerns liefert über die linearisierten Gleichungen (2) stetig differenzierbare δa, δv, δP, also Folgen in ℓ¹, die mit μ im Kern von D𝓕 liegen. Nach Satz W sind sie 0, also auch μ = 0 und h = 0.
Φ_0 ist dort stetig differenzierbar. (φ\*, λ\*) ist also ein isolierter Fixpunkt mit Index ±1. U sei so klein, dass er der einzige in U ist und U keine konstanten φ enthält. Die Homotopie (1 − s)Φ_0 + sΦ_ε hat für kleine ε keinen Fixpunkt auf dem Rand von U.
Sonst gäbe es ε_k → 0, s_k → s und X_k ∈ ∂U mit X_k = (1 − s_k)Φ_0(X_k) + s_kΦ_{ε_k}(X_k). Nach Schritt 3 konvergiert eine Teilfolge gegen ein X ∈ ∂U mit X = Φ_0(X), Widerspruch.
Der Leray-Schauder-Grad von I − Φ_ε auf U ist also ±1, und Φ_ε hat einen Fixpunkt in U. Das ist die Welle aus Satz G. Sie ist nicht konstant, und nach Abschnitt 2 positiv. ∎

**Woher die Idee kommt (kein Teil des Beweises).** Für n → ∞ erfüllt die Welle (v − s)v'/v = −Θ, Θ' = v − 1 (Zeit skaliert), mit einer Front, an der v von b auf a springt, und s = ab ln(b/a)/(b − a), (a + b)/2 − 1 − s + s²/(ab) = 0. Das ist eine Schar von Wellen. Von dort startet `wave.py`.

## 6. Beispiele mit festen Raten: Numerik, kein Beweis

**(a) Raten aus Abschnitt 3** (`wave.py eps`, `results/eps.txt`): Für ε = 10⁻⁷ bis 10⁻⁵ findet das Newton-Verfahren die Welle im vollen Modell mit Restfehler unter 10⁻¹⁰. Der Abstand zur Grenzwelle schrumpft etwa wie ε, die Periode geht gegen 1,000047. Bei ε = 3·10⁻⁵ findet es keine mehr. Raten und Startwerte für ε = 10⁻⁶: `results/rates_eps1e-6.txt` (μI und μR von M nur auf etwa 5 Stellen, Auslöschung) und `results/start_eps1e-6.csv`.

**(b) Mildere Raten, 400 Paare** (800 Städte, `results/mild_n400.npz`). Periode 1, R0 = 29,7. Diese Raten entstanden durch schrittweises Abmildern mit einem Suchprogramm, das hier nicht liegt. Zum Nachrechnen genügen die Dateien:
`results/rates_n400.txt` (Raten und Gewichte als Dezimalzahlen, diese Dezimalzahlen gelten als exakt) und `results/start_n400.csv` (Startwerte x, y, z für M und C, Zeile j = Paar j). C von Paar j − 1 steckt M von Paar j an, M von Paar j steckt C von Paar j an.
Das direkte Lösen der Periodengleichung auf Gittern mit 251, 351 und 501 Punkten gibt Restfehler unter 3·10⁻¹³ (`results/mild.txt`).

| | μS | μI | μR | γ | δ | x\* | F\* | q₁ | (K) a ≤ q₁ | (Z) a ≤ 2q₁ | (B) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| **M** | 12459,5 | 0,00521983 | 0,00561912 | 10439,7 | 11238,2 | 0,999955 | 562206 | 0,00541 | **nein** | **nein** | **nein**: 562206 statt < 24920 |
| **C** | 0,000205494 | 2087,53 | 99,8593 | 2087,53 | 0,140734 | 0,00113168 | 0,181505 | 99,9 | ja | ja | ja (knapp): 0,181505 < 0,181788 |

W: M wird von C mit 1,14273590·10¹³ angesteckt, C von M mit 0,00337053293. (`conditions.py`, `simulate.py`.)

*Direkte Simulation aller 800 Städte* im ursprünglichen Modell (`simulate.py`, eigener Löser ohne Annahme über Wellen). Start auf der Welle: Über drei Perioden bleiben Kleinst- und Größtwert von ln(y/y\*) bei −2,293 und 0,408 und das Maß H bei 0,18154. Halbe Schrittweite bis t = 1,5: ebenso. Längere Läufe fehlen.

**Vorsicht bei Nachrechnungen durch Simulation.** Die Welle zieht nicht alles an. Starts mit 3 % Zufallsstörung oder mit deutlich kleinerer Welle verloren in unseren Läufen rasch an Höhe, bei 1 % Störung sank H in drei Perioden von 0,18 auf 0,16 (`results/sim_n400_noise1e-2.txt`, die übrigen Läufe sind nicht abgelegt). Ob sie nahe Starts anzieht, ist offen. Dass eine gestörte Simulation abklingt, widerlegt die Welle also nicht. Aussagekräftig ist es, die Periodengleichung in Abschnitt 2 direkt zu lösen, ergänzt durch Starts genau auf der Welle mit mehreren Schrittweiten. Als Kontrolle: Erfüllt auch M die Bedingung (Z), darf es nach `../DOPPELT.md` keine Welle geben.

## 7. Dateien

| Datei | Zweck |
|---|---|
| `limit_proof.py` | Beweis von Satz W, etwa eine Minute. Aufruf in `run_all.sh` |
| `check_pointwise.py` | setzt die gespeicherte Lösung mit 40 Stellen in (3) ein, ohne Code aus `limit_proof.py` |
| `wave.py` | Startwerte für den Beweis (`start`), Wellen im vollen Modell (`eps`, `mild`) |
| `simulate.py` | direkte Simulation, gibt alle Raten mit voller Stellenzahl aus, mit Endzeit 0 auch die Startwerte |
| `results/` | Ausgaben aller Läufe, `run_all.sh` erzeugt sie neu |
| `conditions.py` | (K), (Z), (B) mit 40 Stellen |

Benötigt: Python 3, numpy, scipy, mpmath.

## 8. Schwache Stellen

1. **Zuerst angreifen:** Schritt 1 und 2 in Abschnitt 5 (gleichmäßige Schranken in M), und ob (4) stimmt.
2. `limit_proof.py`: die Schranken für die Spalten K < |k| und die Rundungsschranke. Sie setzt voraus, dass die Matrixbibliothek gewöhnlich multipliziert (kein Strassen) und nach IEEE rundet. Es ist keine Intervallrechnung und **nicht** von einem zweiten Programm bestätigt.
3. Kein ausgerechnetes ε. Satz G nennt also Formeln für die Raten, aber keine Zahlen, für die er bewiesen ist.
4. Benutzt, nicht bewiesen: Leray-Schauder-Grad, Arzelà-Ascoli, Index eines nicht entarteten Fixpunkts.
5. **Lean:** nach erster Einschätzung sehr aufwendig. Nötig wären der Rechenbeweis mit einer Matrix von etwa 4.200 Zeilen und der Leray-Schauder-Grad, von dem wir nicht wissen, ob es ihn in Mathlib gibt. Mit einem ausgerechneten ε fiele der Grad weg.
6. 200 Paare sind nicht als kleinste Zahl gezeigt. Mit dieser Sorte Welle fanden wir numerisch nichts unter etwa 170 Paaren. Andere Netze sind kaum untersucht.
