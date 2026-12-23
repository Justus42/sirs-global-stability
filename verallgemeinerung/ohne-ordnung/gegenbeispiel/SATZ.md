# Gegenbeispiel: Bei beliebigen Sterberaten pendelt sich nicht jede Infektion ein

Stand 23.12.2026, Claude Opus 5.6. Nicht in Lean, kein Mathematiker hat das gelesen. Verfasser und beide Prüfer sind dasselbe KI-Modell.
**Status von Satz G (400 Städte, ε = 10⁻²⁰): geprüft.** Bericht `pruefungen/pr-135.md` (Pull Request 136) zur Fassung `f3d3559`, danach wurden dort nur dessen kleine Befunde eingearbeitet.
**Status des milderen Beispiels (800 Städte): numerisch, kein Beweis.** Nachgerechnet in `pruefungen/pr-135-numerik.md` (Pull Request 138): Die Welle gibt es dort, sie ist aber **instabil**.
**Neuheit:** In einer begrenzten Suche wurde kein solches Beispiel gefunden (`literatur/2026-12-23_gegenbeispiel-sterberaten.md`, Pull Request 137). Verwandte Arbeiten am Ende von Abschnitt 1.
Baut auf `../SATZ.md` (**[O]**) und `../DOPPELT.md` auf. Modell und Bezeichnungen wie dort, ohne Impfung (ν = 0), g(y) = y.

## 1. Ergebnis

Offen war (`../SATZ.md`, Abschnitt 1, letzte Zeile): R0 > 1, beliebige positive Sterberaten, mehrere Städte. Läuft jede Lösung mit Infektion ins Gleichgewicht mit Infektion? Die Antwort ist **nein**: Nicht **jede** Lösung tut das. Ob es **fast jede** tut, ist damit nicht entschieden.

**Satz G.** Das Netz aus Abschnitt 3 mit **ε = 10⁻²⁰** besteht aus 400 offenen Städten. Alle Raten sind feste positive rationale Zahlen, das Netz ist irreduzibel, und R0 > 1. Es hat eine positive, periodische, nicht konstante Lösung. Diese Lösung läuft nicht ins Gleichgewicht.

Das Netz ist ein Ring aus 200 gleichen Paaren (M, C). Jede Stadt wird nur von ihrer Vorgängerin angesteckt. Eine Welle läuft im Ring um. Ihre Periode liegt zwischen 1,00004 und 1,00005.

| Teil | Wie gestützt |
|---|---|
| Welle im Grenzmodell (ε = 0) | rechnergestützter Beweis mit Fehlerschranken, `limit_proof.py`, Abschnitt 4 |
| Von dort zum echten Modell mit ε = 10⁻²⁰ | Beweis von Hand, Zahlen mit `explicit_rates.py` eingesetzt, Abschnitt 5 |
| Beispiele mit milderen festen Raten (ε = 10⁻⁶; 400 Paare) | **Numerik, kein Beweis**, Abschnitt 6, nachgerechnet in Pull Request 138 |

Abschnitt 4 des Protokolls verlangt exakte Parameter, einen strengen Nachweis und zwei unabhängig geschriebene Programme. Für Satz G liegt beides vor. Das zweite Programm gehört zum Prüfbericht (Intervallrechnung, `pruefungen/code/pr-135/`).

**Was nicht widerlegt ist.**
- Die Vermutung von Gatti und Como: Dort sterben und kommen keine Menschen dazu.
- Der Hauptsatz und Satz 3 und 4 (Bedingungen (K), (B), (Z)): Dort muss **jede** Stadt eine Bedingung erfüllen. Die Städte C erfüllen (K) und (Z). Die Städte M erfüllen **keine**: Im Netz aus Satz G ist dort a = 10²⁰, 2q₁ ≈ 8·10⁻¹⁹, und F\* ≈ 1,25·10³⁸ liegt weit über der Schranke von (B), etwa 2·10²⁰. Zahlen für das mildere Beispiel in Abschnitt 6.
- Satz 2: Das Gleichgewicht ist stabil, auch in diesen Netzen. Wer nahe am Gleichgewicht startet, bleibt in seiner Nähe.
- „**Fast jede** Lösung mit Infektion läuft ins Gleichgewicht.“ Satz G liefert **eine** genau getroffene Lösung, die es nicht tut (und ihre zeitlichen Verschiebungen). Er sagt nichts darüber, was nahe Starts tun.

**Ist die Welle stabil?** Satz G sagt dazu nichts.
- *Milderes Beispiel, 800 Städte:* **nein**, nach der Rechnung aus Pull Request 138 (Numerik). Kleine Abweichungen von der Welle wachsen je Umlauf um etwa 18 %. In allen dort gerechneten Läufen verschwand die Welle nach einer Störung, und alles lief ins Gleichgewicht. In der Wirklichkeit und in gewöhnlichen Simulationen sähe man sie also nicht auf Dauer.
- *Beispiel aus Satz G, 400 Städte, ε = 10⁻²⁰:* **nicht gerechnet**. Im Grenzmodell (ε = 0, gleiche m, c und n) ist die Welle nach Pull Request 138 numerisch instabil. Für ε = 10⁻²⁰ ist dasselbe zu erwarten, aber nicht gezeigt.

Die Raten sind medizinisch sinnlos. Eine Stadt ohne Infektion hat hier 1 Einwohner (Normierung). Im Gleichgewicht aus Satz G hat M etwa 1,3·10¹⁸ Infizierte und C etwa 10⁻⁶⁰, das Gewicht W(M von C) ist etwa 10⁹⁸. In den mildesten gerechneten Beispielen sterben Empfängliche in M über zwei Millionen Mal so schnell wie Infizierte und Immune, in Satz G noch viel schneller. Der Satz sagt nur: Für beliebige positive Raten konvergiert nicht jeder Verlauf. Wo zwischen den bewiesenen Bedingungen und solchen Raten die Grenze liegt, bleibt offen.

**Verwandte Arbeiten** (nach der Literaturnotiz aus Pull Request 137 und deren Prüfung in `pruefungen/pr-137.md`, Pull Request 133).
- Scarabel, Coldwell und Cassidy, „Genuine and spurious bistability in a simple epidemic model with waning immunity“, [arXiv 2511.09196](https://arxiv.org/abs/2511.09196), November 2025. In **einer** Bevölkerung mit zeitlich konstanten Raten gibt es dort numerisch ein stabiles Gleichgewicht mit Infektion und daneben eine stabile Schwingung. „Lokal stabil, aber nicht jeder Verlauf läuft hinein“ ist als Phänomen also **nicht neu**.
  Die Ursache ist dort eine andere: Ansteckungskraft und Verlust der Immunität hängen von der Zeit seit der Ansteckung ab. Hier hat jede Stadt nur die einfachen Gruppen S, I und R.
- Li, Song, Zhang und Zhou, „Time-periodic solutions of an SIS epidemic model“, [arXiv 2610.29062](https://arxiv.org/abs/2610.29062), Oktober 2026, Vorabdruck. Dort schwingt ein SIS-Modell mit ortsabhängigen, zeitlich konstanten Raten. Dass Unterschiede zwischen Orten bei festen Raten das Einpendeln verhindern können, ist als Gedanke also ebenfalls nicht neu. Dort müssen Infizierte aber zusätzlich schneller wandern als Empfängliche.
  Weitere Unterschiede: Es gibt dort keine Immunität, keine Geburten und Todesfälle und eine andere Ansteckungsformel. Die Schwingung ist klein (Hopf-Verzweigung), hier ist die Welle groß. Instabil ist das Gleichgewicht dort im Beispiel mit vier Orten. Ob es neben der periodischen Lösung stabil ist, sagt die Arbeit nicht. Hier ist es stabil. Keine der beiden Aussagen folgt erkennbar aus der anderen.
- Schwingungen durch Verzögerung, etwa durch eine feste Immunitätsdauer, sind seit Jahrzehnten bekannt (Hethcote, Stech, van den Driessche 1981). Hier gibt es keine Verzögerung.
- Lin und So (1990, 1993) nennen die globale Stabilität bei **einer** Sterberate je Gruppe ein offenes Problem. Das Gegenbeispiel sagt dazu nichts: Bei einer Sterberate je Stadt gilt (K), und der Hauptsatz greift (γ, δ > 0, irreduzibles Netz). Dort kann es kein solches Beispiel geben.

## 2. Umrechnung

In einer Stadt sei p = x/x\*, v = y/y\*, u = z/z\*, φ = F/F\* (Ansteckungsdruck durch seinen Wert im Gleichgewicht), r = γ + μI, e = δ + μR, A = μS, B = δz\*/x\*. Dann ist das Modell genau

```
p' = A(1 − p) − F*(pφ − 1) + B(u − 1) ,     v' = r(pφ − v) ,     u' = e(v − u) .                      (1)
```

Im Gleichgewicht gilt B = F\*γδ/(re) < F\* und 1/x\* = 1 + (F\* − B)/A. Umgekehrt gehören zu A, r, e > 0 und 0 < B < F\* immer positive Raten: Man wählt γ < r und δ < e mit γδ = reB/F\*.
Im Ring ist φ der Stadt gleich v der Vorgängerin. Die Gewichte sind W = F\*r'/(F\*' x\*'), gestrichene Größen gehören zur Vorgängerin. Weil es ein Gleichgewicht mit Infektion gibt, ist R0 > 1 (R0² = 1/(x\*(M)·x\*(C))).

Zu φ > 0 mit Periode 1 hat (1) genau eine Lösung mit Periode 1, und sie ist positiv: Das System ist linear, die Einträge neben der Diagonale sind ≥ 0, der Zufluss A + F\* − B ist positiv, und ohne Zufluss fällt x\*p + y\*v + z\*u mit mindestens der Rate min(μS, μI, μR).

**Welle.** Sei n die Zahl der Paare. Paar j verhalte sich wie Paar 0, um j/n Perioden verspätet. Dann genügt ein Paar: φ kommt in M hinein, heraus kommt v_M, das geht in C hinein, heraus kommt v_C, und verlangt wird φ(t) = v_C(t + 1/n).

## 3. Raten

m = 39,9 = 399/10, c = 0,5694 = 5694/10000, n = 200, ε = 10⁻²⁰.

| | μS | γ | μI | δ | μR | F\* |
|---|---|---|---|---|---|---|
| **M** | 1/ε | (1 − mε²)/ε | mε | (1 − 2mε²)/((1 − mε²)ε) | mε/(1 − mε²) | 1/(2mε²) |
| **C** | ε² | 1/(2ε) | 1/(2ε) | 2ε/(c + ε) | 1 − 2ε/(c + ε) | c + ε |

Daraus folgt für (1):

| | A | B | r | e | x\* | y\* |
|---|---|---|---|---|---|---|
| **M** | 1/ε | F\* − 1 | 1/ε | 1/ε | 1/(1 + ε) | F\*x\*/r |
| **C** | ε² | ε | 1/ε | 1 | ε²/(ε² + c) | F\*x\*/r |

Gewichte: W(M von C) = F\*(M)/y\*(C), W(C von M) = F\*(C)/y\*(M). R0² = (1 + ε)(1 + c/ε²) > 1.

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

**Satz W.** (3) hat für n = 200, m = 399/10, c = 5694/10000 eine Lösung mit a, v, P > 0, nicht konstant, |λ − 1,000046786| < 10⁻⁹.

*Beweis (rechnergestützt, Newton-Kantorowitsch).* Raum X: λ ∈ ℂ und die Folgen der Fourier-Koeffizienten von a, v, P in ℓ¹, Norm |λ| + ‖a‖ + 0,3‖v‖ + 10‖P‖. ℓ¹ ist eine Banachalgebra (Faltung), S hat Norm 1. 𝓕(X) = 0 sei (3), linke minus rechte Seite, dazu eine Phasenbedingung η(a − ā) = 0 (ā aus der Näherung X̄, η ein fester linearer Ausdruck in den Fourier-Koeffizienten, reell für reelle Funktionen).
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
Die Näherung gehört zu reellen Funktionen und (3) bleibt beim Konjugieren gleich, also ist die einzige Nullstelle reell. a und P lösen Gleichungen der Form f' = f·(…), haben also keine Nullstelle, und a(0) ≈ 1,165, P(0) ≈ 1,050. Aus av = 1 folgt v > 0. Der erste Koeffizient von a hat Betrag etwa 0,98, die Lösung ist also nicht konstant. ∎

## 5. Von ε = 0 zu ε = 10⁻²⁰

Die Strichableitung ' ist hier nach der wahren Zeit, alle Funktionen haben Periode λ mit 0,99 ≤ λ ≤ 1,01. |f| ist das Maximum. Kleine Buchstaben mit Dach sind obere Schranken. `explicit_rates.py` setzt alle Zahlen ein. Es rechnet mit 60 Stellen, die Konstanten aus `limit_proof.py` sind aber gewöhnliche Gleitkommazahlen mit kleinem Zuschlag. Streng gerundet ist die Rechnung des Prüfers (`section5.py` in `pruefungen/code/pr-135/`): 7,76·10⁻⁸ statt der 10⁻⁷, die in Schritt 3 erlaubt sind.

**Idee.** Zu einem Eingang φ löst man das echte Modell. Es erfüllt die Grenzgleichungen bis auf kleine Fehler ρ₁, ρ₂, θ. Mit genau diesen Fehlern als Störung löst man die Grenzgleichungen im Ring neu und bekommt einen neuen Eingang φ̃. Ein Fixpunkt φ̃ = φ ist eine Welle des echten Modells. Den Fixpunkt liefert der Satz von Schauder.

**Menge 𝒦.** Alle (φ, λ) mit φ stetig und periodisch, c₁ ≤ φ ≤ c₂, |φ'| ≤ L = 10⁹/0,99, 0,99 ≤ λ ≤ 1,01. Dabei sind c₁, c₂ etwas weiter als die Werte der Grenzwelle (0,0782 und 1,548). In skalierter Zeit (Periode 1) ist 𝒦 konvex und kompakt in C⁰ × ℝ.

**Schritt 1, Stadt M mit Eingang φ.** Hier ist A = r = e = 1/ε, F = 1/(2mε²), B = F − 1. Sei κ = 1 − 2mε², Z = v + 2mεp + κu und ζ = Z/(1 + κ). Aus (1) folgt genau

```
Z' = 2m [ (1 − p) + ε(1 − v) ] .                                                                      (4)
```

- *Erste Schranke V für u und v.* Mittel(v) = Mittel(u) und Mittel(p) = 1 + ε(1 − Mittel(v)) ≤ 1 + ε. Das Mittel der p-Gleichung gibt B·Mittel(u) ≤ (A + Fc₂)(1 + ε). Also ist Mittel(Z) beschränkt, und wegen Z' ≤ 2m(1 + ε) auch Z ≤ Mittel(Z) + 1,01·2m(1 + ε). Es ist v ≤ Z und κu ≤ Z.
- *p:* Am Maximum von p ist (A + Fφ)p = A + 1 + Bu, also p̂ = (A + 1 + BV)/(A + Fc₁).
- *ζ:* |ζ'| ≤ ζ̂₁ = 2m(1 + p̂ + ε(1 + V))/(1 + κ).
- *u − ζ:* Für w = u − ζ ist w' = −(1 + κ)w/ε − 2mp − ζ', also |w| ≤ Ŵ = ε(2mp̂ + ζ̂₁)/(1 + κ). Aus v − ζ = −κw − 2mεp folgt |v − ζ| ≤ X̂ = Ŵ + 2mεp̂ und |u'| = |v − u|/ε ≤ (Ŵ + X̂)/ε.
- *pφ − v:* Sei q = 1 + (A(1 − p) + B(u − 1))/F = u + 2mε²(1 − u) + 2mε(1 − p) und y = pφ − q. Dann ist p' = −Fy und y' = −(Fφ + A)y + φ'p − κu', also |y| ≤ ŷ = (Lp̂ + (Ŵ + X̂)/ε)/(Fc₁). Damit |pφ − v| ≤ Δ = ŷ + Ŵ + X̂ + 2mε²(1 + V) + 2mε(1 + p̂) und |v'| ≤ Δ/ε.
- *Ergebnis:* ζ' = m(1 − ζ/φ) + ρ₁ mit |ρ₁| ≤ m[(X̂ + Δ)/c₁ + ε(1 + V)] + 2m²ε²(1 + p̂ + ε(1 + V)). Am Maximum und Minimum von ζ folgt c₁(1 − |ρ₁|/m) ≤ ζ ≤ c₂(1 + |ρ₁|/m).

Damit wird V = max ζ + X̂ + Ŵ viel kleiner als die erste Schranke. Man setzt diesen Wert ein und wiederholt die Rechnung (dreimal). Es bleibt V = 1,548, p̂ = 19,8, |ρ₁| ≤ 4,4·10⁻¹⁴.

**Schritt 2, Stadt C mit Eingang ψ = v_M.** Hier ist A = ε², F = c + ε, B = ε, r = 1/ε, e = 1, und ψ̂ = min ζ − X̂ ≤ ψ ≤ V.

- Am Maximum von p₂ ist (ε² + (c + ε)ψ)p₂ = ε² + c + εu₂ und u₂ ≤ max v₂ ≤ V·max p₂. Also p₂ ≤ p̂₂ = (ε² + c)/(ε² + (c + ε)ψ̂ − εV). Am Minimum: p₂ ≥ p̌₂ = (ε² + c)/(ε² + (c + ε)V).
- |p₂'| ≤ p̂₂₁ = ε² + c + εVp̂₂ + (ε² + (c + ε)V)p̂₂.
- |v₂ − p₂ψ| ≤ Ê = ε(p̂₂₁V + p̂₂Δ/ε) und |v₂'| ≤ Ê/ε.
- p₂' = c(1 − p₂ζ) + ρ₂ mit |ρ₂| ≤ ε²(1 + p̂₂) + 2εVp̂₂ + cp̂₂X̂.
- Sei θ = ln(v₂/(p₂ζ)). Mit Ê₂ = Ê + p̂₂X̂ und g = p̌₂·min ζ ist |θ| ≤ Ê₂/(g − Ê₂) und |θ'| ≤ (Ê/ε)/(g − Ê₂) + p̂₂₁/p̌₂ + ζ̂₁/min ζ.

Es ist |ρ₂| ≤ 2,1·10⁻¹⁶ und |θ| ≤ 2,2·10⁻¹⁴.

**Schritt 3, gestörte Grenzgleichungen im Ring.** Gesucht sind periodische ζ̃, p̃₂ und λ̃ mit

```
ζ̃' = m(1 − ζ̃/φ̃) + ρ₁ ,     p̃₂' = c(1 − p̃₂ζ̃) + ρ₂ ,     φ̃ = S(p̃₂ ζ̃ e^θ) .                             (5)
```

Mit a = 1/ζ̃, v = ζ̃, P = 1/p̃₂ (Zeit auf Periode 1 gebracht) ist das (3) mit zusätzlicher rechter Seite G(X):

```
G_a = λ̃ [ m a S(Pa)(e^(−Sθ) − 1) − a²ρ₁ ] ,   G_v = λ̃ [ −m S(Pa) v (e^(−Sθ) − 1) + ρ₁ ] ,   G_P = −λ̃ P²ρ₂ .
```

(Umgekehrt gilt für jede Lösung mit a > 0 wieder av = 1: w = av − 1 erfüllt w' = −λ̃a(m + ρ₁)w.)
𝒜 aus Abschnitt 4 bildet auch L² nach ℓ¹ ab, mit Konstanten C_a, C_v, C_P (Wurzel der Quadratsumme der Spaltennormen). Ersetzt man 𝒜 durch das Mittel mit seiner komplex konjugierten Form, bleiben alle Schranken gültig, und reelle Funktionen bleiben reell.
Auf der Kugel mit Radius R = 10⁻⁷ um die Näherung prüft das Programm

- Y + C_a|G_a| + C_v|G_v| + C_P|G_P| + (Z₁ + G(R) + Lip)·R < R (Ergebnis 0,98·10⁻⁷ mit K = 700, 0,81·10⁻⁷ mit K = 800),
- Z₁ + G(R) + Lip < 1 (0,65 und 0,49), wobei Lip eine grobe Schranke für die Lipschitz-Konstante von 𝒜G ist.

Also ist X ↦ X − 𝒜(𝓕(X) − G(X)) dort eine Kontraktion, und (5) hat in der Kugel genau eine Lösung. Sie hängt stetig von (ρ₁, ρ₂, θ) in C⁰ ab. Auf der Kugel sind a, v, P positiv, mit Schranken aus den Fourier-Koeffizienten.

**Schritt 4, Fixpunkt.** Sei Ψ(φ, λ) = (φ̃, λ̃).

- *Ψ bildet 𝒦 in sich ab:* Das Programm prüft c₁ ≤ φ̃ ≤ c₂, |λ̃ − 1| < 0,01 und |φ̃'| ≤ φ̃·(|p̃₂'/p̃₂| + |ζ̃'/ζ̃| + |θ'|) < L. (In skalierter Zeit gerechnet: höchstens 2,3·10⁶, erlaubt sind dort 10⁹. Der Unterschied zur wahren Zeit liegt unter 2 %.)
- *Ψ ist stetig:* Die periodische Lösung von (1) hängt stetig von (φ, λ) ab (linear, eindeutig), also auch ρ₁, ρ₂, θ in C⁰, und dann φ̃, λ̃ nach Schritt 3.
- Nach dem Satz von Schauder gibt es (φ, λ) ∈ 𝒦 mit φ̃ = φ, λ̃ = λ.
- *Das ist eine Welle:* ζ und ζ̃ lösen beide ζ' = m(1 − ζ/φ) + ρ₁. Diese Gleichung hat nur eine periodische Lösung, also ζ̃ = ζ. Ebenso p̃₂ = p₂. Damit ist φ = φ̃ = S(p₂ζe^θ) = S(v₂). Das ist die Bedingung aus Abschnitt 2.
- Sie ist nicht konstant, denn 1/ζ hat bis auf 10⁻⁷ denselben ersten Fourier-Koeffizienten wie die Grenzwelle (Betrag 0,98). Nach Abschnitt 2 ist sie positiv. ∎

**Woher die Idee kommt (kein Teil des Beweises).** Für n → ∞ erfüllt die Welle (v − s)v'/v = −Θ, Θ' = v − 1 (Zeit skaliert), mit einer Front, an der v von b auf a springt, und s = ab ln(b/a)/(b − a), (a + b)/2 − 1 − s + s²/(ab) = 0. Das ist eine Schar von Wellen. Von dort startet `wave.py`.

## 6. Beispiele mit festen Raten: Numerik, kein Beweis

Nachgerechnet mit eigenen Programmen in `pruefungen/pr-135-numerik.md` (Pull Request 138): Raten und Welle bestätigt, mit zwei verschiedenen Verfahren. Die Welle in (b) ist instabil.

**(a) Raten aus Abschnitt 3 mit größerem ε** (hier γ = δ in M, sonst gleich; `wave.py eps`, `results/eps.txt`): Für ε = 10⁻⁷ bis 10⁻⁵ findet das Newton-Verfahren die Welle im vollen Modell mit Restfehler unter 10⁻¹⁰. Der Abstand zur Grenzwelle schrumpft etwa wie ε, die Periode geht gegen 1,000047. Bei ε = 3·10⁻⁵ findet es keine mehr. Raten und Startwerte für ε = 10⁻⁶: `results/rates_eps1e-6.txt` (μI und μR von M nur auf etwa 5 Stellen, Auslöschung) und `results/start_eps1e-6.csv`.

**(b) Mildere Raten, 400 Paare** (800 Städte, `results/mild_n400.npz`). Periode 1, R0 = 29,7. Diese Raten entstanden durch schrittweises Abmildern mit einem Suchprogramm, das hier nicht liegt. Zum Nachrechnen genügen die Dateien:
`results/rates_n400.txt` (Raten und Gewichte als Dezimalzahlen, diese Dezimalzahlen gelten als exakt) und `results/start_n400.csv` (Startwerte x, y, z für M und C, Zeile j = Paar j). C von Paar j − 1 steckt M von Paar j an, M von Paar j steckt C von Paar j an.
Das direkte Lösen der Periodengleichung auf Gittern mit 251, 351 und 501 Punkten gibt Restfehler unter 3·10⁻¹³ (`results/mild.txt`).

| | μS | μI | μR | γ | δ | x\* | F\* | q₁ | (K) a ≤ q₁ | (Z) a ≤ 2q₁ | (B) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| **M** | 12459,5 | 0,00521983 | 0,00561912 | 10439,7 | 11238,2 | 0,999955 | 562206 | 0,00541 | **nein** | **nein** | **nein**: 562206 statt < 24920 |
| **C** | 0,000205494 | 2087,53 | 99,8593 | 2087,53 | 0,140734 | 0,00113168 | 0,181505 | 99,9 | ja | ja | ja (knapp): 0,181505 < 0,181788 |

W: M wird von C mit 1,14273590·10¹³ angesteckt, C von M mit 0,00337053293. (`conditions.py`, `simulate.py`.)

*Direkte Simulation aller 800 Städte* im ursprünglichen Modell (`simulate.py`, eigener Löser ohne Annahme über Wellen). Start auf der Welle: Über drei Perioden bleiben Kleinst- und Größtwert von ln(y/y\*) bei −2,293 und 0,408 und das Maß H bei 0,18154. Halbe Schrittweite bis t = 1,5: ebenso. In längeren Läufen (Pull Request 138) bricht auch dieser Start nach etwa 116 bis 153 Umläufen ab und läuft ins Gleichgewicht, umso später, je genauer gerechnet wird. Das passt zu einer echten, aber instabilen periodischen Lösung.

**Vorsicht bei Nachrechnungen durch Simulation.** Die Welle ist instabil: Eine kleine Abweichung wächst je Umlauf um den Faktor 1,178 (Pull Request 138). Starts mit 3 % Zufallsstörung oder mit deutlich kleinerer Welle verloren in unseren Läufen rasch an Höhe, bei 1 % Störung sank H in drei Perioden von 0,18 auf 0,16 (`results/sim_n400_noise1e-2.txt`, die übrigen Läufe sind nicht abgelegt). Dass eine gestörte Simulation abklingt, widerlegt die Welle also nicht. Aussagekräftig ist es, die Periodengleichung in Abschnitt 2 direkt zu lösen, ergänzt durch Starts genau auf der Welle mit mehreren Schrittweiten. Als Kontrolle: Erfüllt auch M die Bedingung (Z), darf es nach `../DOPPELT.md` keine Welle geben.

## 7. Dateien

| Datei | Zweck |
|---|---|
| `limit_proof.py` | Beweis von Satz W, etwa eine Minute. Aufruf in `run_all.sh` |
| `check_pointwise.py` | setzt die gespeicherte Lösung mit 40 Stellen in (3) ein, ohne Code aus `limit_proof.py` |
| `explicit_rates.py` | setzt ε = 10⁻²⁰ in die Schranken aus Abschnitt 5 ein, unter einer Sekunde |
| `wave.py` | Startwerte für den Beweis (`start`), Wellen im vollen Modell (`eps`, `mild`) |
| `simulate.py` | direkte Simulation, gibt alle Raten mit voller Stellenzahl aus, mit Endzeit 0 auch die Startwerte |
| `results/` | Ausgaben aller Läufe, `run_all.sh` erzeugt sie neu |
| `conditions.py` | (K), (Z), (B) mit 40 Stellen |

Benötigt: Python 3, numpy, scipy, mpmath.

## 8. Schwache Stellen

1. **Abschnitt 5 ist ein Beweis von Hand.** Der Prüfer hat ihn Schritt für Schritt nachgerechnet. Verfasser und Prüfer sind aber dasselbe Modell. Wer noch einmal prüft, sollte bei (4), Schritt 1 und der Störung G beginnen.
2. `limit_proof.py` ist keine Intervallrechnung. Es setzt voraus, dass die Matrixbibliothek gewöhnlich multipliziert (kein Strassen) und nach IEEE rundet. Satz W stützt sich deshalb auch auf das unabhängige Programm des Prüfers in Intervallrechnung (`wave_interval.py`, gleiches Ergebnis).
3. ε = 10⁻²⁰ ist kaum optimiert. Bei 10⁻¹⁹ reichen die Schranken schon nicht mehr. Die Numerik findet die Welle bis 10⁻⁵.
4. Benutzt, nicht bewiesen: die bekannten Fixpunktsätze von Banach und Schauder und der Satz von Arzelà-Ascoli. Der Prüfer hat ihre Anwendung geprüft.
5. **Lean:** eine vorläufige Einschätzung steht in `versuche/gegenbeispiel-einfacher.md`.
6. Ob die Welle aus Satz G instabil ist, ist nicht gerechnet (Abschnitt 1). Nicht untersucht ist auch, ob es andere, vielleicht stabile Wellen gibt.
7. 200 Paare sind nicht als kleinste Zahl gezeigt. Mit dieser Sorte Welle fanden wir numerisch nichts unter etwa 170 Paaren. Andere Netze sind kaum untersucht.
