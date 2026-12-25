# Netze, die nicht zusammenhängen: Gilt das Schwellenverhalten von Gatti und Como?

Stand 26.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**. Beweis von Hand, nicht in Lean, von keinem Mathematiker gelesen. Eine andere Sitzung (KI) hat den Stand `d62d90c` gegengelesen (`pruefungen/pr-296.md`), ihre Einwände sind hier eingearbeitet. Neuheit nicht belegt (Abschnitt 6).
Vorprüfung im Auftrag von Justus, eine Runde. Hinweise aus einer Einschätzung von Gemini, die Justus weitergab, sind mit **[Gemini]** gekennzeichnet (Abschnitt 5).

## 1. Antwort

- **Die Vermutung stimmt.** Welche Städte am Anfang infiziert sind, legt genau einen Grenzzustand fest. Wie viele dort infiziert sind, ist egal. Es kann aber mehrere Grenzzustände geben, je nach Start.
- **Als fertiger Baustein reicht unser Netzsatz dafür nicht.** Er gilt für zusammenhängende Netze ohne Zustrom. Ein Teil, der nur Ansteckung empfängt, hat aber einen Zustrom, und der pendelt sich erst mit der Zeit ein. Hängen die Teile gar nicht zusammen, folgt es direkt.
- **Dieselbe Funktion V trägt auch mit Zustrom.** Es fehlen zwei Hilfssätze, hier von Hand bewiesen: Lemma 2 und, kurz, Lemma 1. Bedingungen an die Raten brauchen sie nicht.
- **Neu im Repo ist die Aussage nicht.** Satz D in `netzsatz-reisende/SATZ.md` (24.12., von einer anderen Sitzung gelesen, „behauptet“) sagt schon für das größere Modell, dass jeder Verlauf in ein Gleichgewicht läuft, und nach dem Beweis auch, dass es nur davon abhängt, welche Teile Infizierte bekommen. Hier kommen dazu: die ausdrückliche Regel T(B), die Liste aller Gleichgewichte, welches davon stabil ist, und für Modell (1) ein eigener, kürzerer Beweis ohne Grenzmengen und ohne Linearisierung.
- **Kein Gegenbeispiel** in 720 Zufallsläufen und 156 weiteren mit lebenslanger Immunität in manchen Städten.
- **Neuheit eher gering:** Das Schema „Teil für Teil“ und das Muster der Gleichgewichte sind seit 2014 veröffentlicht (Du und Li), angewandt auf andere Modelle. Neu ist im Kern nur, dass SIRS ihre Hauptannahme erfüllt (Lemma 1 und 2). Gatti und Como nennen nicht zusammenhängende Netze aber ausdrücklich als offene nächste Richtung.
- **Aufwand in Lean:** geschätzt 750 bis 1.100 Zeilen (Abschnitt 7).

## 2. Modell, Aussage, Beispiel

Gatti und Como, arXiv 2604.21065v2 (18.09.2026, Volltext gelesen), Gleichung (1), Anteile x + y + z = 1 in jeder Stadt:

```
x_i' = δ_i z_i − x_i Σ_j W_ij y_j ,   y_i' = x_i Σ_j W_ij y_j − γ_i y_i ,   z_i' = γ_i y_i − δ_i z_i            (1)
```

Dort ist W ≥ 0 **irreduzibel** (jede Stadt erreicht jede), γ_i, δ_i > 0 dürfen je Stadt verschieden sein. Bewiesen sind dort das Aussterben bei R0 ≤ 1 (Theorem 2), genau ein Gleichgewicht mit Infektion bei R0 > 1 (Corollary 1) und dessen lokale Stabilität (Theorem 3). Dass jeder infizierte Start dorthin läuft, ist dort Vermutung. In unserem Repo ist das bewiesen, in Lean und ohne weitere Bedingung.

**Unser Modell ist dasselbe.** `lean/SIRS/Model.lean` ist (1) mit denselben Voraussetzungen, der Beweis steht in `SIRS/Threshold/` und `SIRS/Global/`. Im registrierten Eintrag 1 ist es `threshold_basic`. Der als „Netzsatz“ registrierte Eintrag betrifft das größere Modell mit zwei Stadien und Impfung, ebenfalls nur für zusammenhängende Netze.

**Jetzt:** W ≥ 0 beliebig, γ_i, δ_i > 0. „j steckt i an“ heißt W_ij > 0. Ein **Teil** ist eine größte Gruppe von Städten, in der die Infektion von jeder in jede gelangen kann. Eine Stadt, die mit keiner anderen so verbunden ist, ist ein Teil für sich, auch wenn sie sich selbst nicht ansteckt (W_ii = 0, dann ist ihr R0 = 0). R0(C) ist der Spektralradius von diag(γ)^(−1)W, nur mit den Städten aus C. Die Zahl R0 des ganzen Netzes ist das größte R0(C). Ein Teil heißt **selbsttragend**, wenn R0(C) > 1 ist.

Für eine Menge B von Städten sei A(B) die Menge der Städte aus B und aller, die von B aus direkt oder über andere erreichbar sind. T(B) sei die Menge aller Städte in selbsttragenden Teilen C ⊂ A(B) und aller, die von solchen Teilen aus erreichbar sind.

> **Satz.** B sei die Menge der Städte mit y_i(0) > 0.
> 1. Zu T = T(B) gibt es genau ein Gleichgewicht e^T mit y_i > 0 genau für i ∈ T. **Der Verlauf läuft gegen e^T.**
> 2. Andere Gleichgewichte gibt es nicht: Jedes ist ein e^T mit T = T(B) für ein B.
> 3. Ist R0 ≤ 1, dann ist T immer leer, und die Infektion stirbt bei jedem Start aus.
> 4. Sei T_max = T(alle Städte). Dann ist e^(T_max) stabil. Alle anderen e^T sind instabil. Startet jede Stadt mit Infizierten, läuft alles nach e^(T_max).

**Der Unterschied zum zusammenhängenden Netz:** Bei R0 > 1 kann es mehrere Gleichgewichte mit Infektion geben, in manchen Städten kann die Infektion fehlen, und sie kann in einem ganzen Teil bleiben, dessen eigenes R0 unter 1 liegt.

**Beispiel** (`example.py`, γ = 1, δ = 0,1): A (R0 = 2) und C (R0 = 1,5) stecken beide B an (eigenes R0 = 0,5), B steckt niemand anderen an.

| am Anfang infiziert | Infizierte am Ende in A, B, C (Prozent) |
|---|---|
| nur B | 0 / 0 / 0 |
| A | 4,55 / 2,55 / 0 |
| C | 0 / 1,96 / 3,03 |
| A und C | 4,55 / 3,43 / 3,03 (als einziges stabil) |

## 3. Zwei Hilfssätze für einen Teil mit Zustrom

Sei C ein Teil, h_i(t) ≥ 0 stetig der Zustrom in Stadt i ∈ C und h_i(t) → h_i^∞. Im Teil gilt also (1) mit der Kraft F_i = Σ_(j∈C) W_ij y_j + h_i statt Σ_j W_ij y_j.

### Lemma 1: R0(C) ≤ 1 und h^∞ = 0. Dann gehen y und z in C gegen 0.

*Beweis.* Es gibt v > 0 mit Σ_(j∈C) W_ij v_j ≤ γ_i v_i (Perron-Eigenvektor; für eine Stadt ohne eigene Ansteckung jedes v > 0). Sei m = max_i y_i/v_i, angenommen bei i. Mit x_i ≤ 1 − y_i ist dort

```
y_i' ≤ (1 − y_i)(m γ_i v_i + h_i) − γ_i m v_i ≤ h_i − γ_i v_i² m² ,   also   m' ≤ max_k h_k/v_k − m² min_k γ_k v_k .      (2)
```

(m ist lokal Lipschitz, m' meint die obere rechte Ableitung.) Geht h gegen 0, dann auch m, und mit y auch z. ∎

h muss dafür nicht integrierbar sein. Aus (2) folgt auch: Bleiben h und der Start klein, bleibt m klein.

### Lemma 2: h^∞ ≠ 0, oder h^∞ = 0 und R0(C) > 1. Ab einem Zeitpunkt sei x, y, z > 0 in C. Dann läuft C gegen das einzige Gleichgewicht e = (x\*, y\*, z\*) mit y\* > 0 zum festen Zustrom h^∞.

*Existenz von e.* Im Gleichgewicht ist y_i = F_i/(γ_i + (1 + γ_i/δ_i)F_i). Bei h^∞ ≠ 0 wächst die Folge, die mit y = 0 beginnt und diese Formel wiederholt anwendet, beschränkt gegen eine Lösung. Sie ist überall > 0, weil h^∞ irgendwo > 0 ist und C zusammenhängt. Bei h^∞ = 0 ist das Corollary 1 von Gatti und Como. Es ist x_i\* = 1/(1 + (1/γ_i + 1/δ_i)F_i\*) > 0.

*Gewichte.* Sei M_ij = x_i\* W_ij y_j\* und J_i = γ_i y_i\* = Σ_(j∈C) M_ij + x_i\* h_i^∞. Es gibt c_i > 0 mit

```
S_i := c_i J_i − Σ_(j∈C) c_j M_ji ≥ 0 .
```

Denn P_ij = M_ij/J_i ist irreduzibel mit Zeilensummen ≤ 1. Bei h^∞ = 0 sind alle Summen 1, dann nimm die stationäre Verteilung b > 0 (S = 0). Sonst ist eine Summe < 1, der Spektralradius ist < 1, und b = (1, …, 1)(I − P)^(−1) hat Einträge ≥ 1 (S = 1). Setze c_i = b_i/J_i.

*Die Funktion* ist die aus `SIRS/Global/EntropyV.lean`:

```
V = Σ_(i∈C) c_i [ x − x* − x* ln(x/x*) + y − y* − y* ln(y/y*) + y*( z ln(z/z*) − z + z* ) ]_i .
```

Sei H(r) = r − 1 − ln r ≥ 0, E(r) = r ln r − r + 1 ≥ 0, s = x/x\*, v = y/y\*, w = z/z\*. Dann ist auf jedem Verlauf

```
V' = − D0 − Σ_i c_i J_i (1 − x_i) H(w_i/s_i) − Σ_ij c_i M_ij H(s_i v_j/v_i) − Σ_i S_i H(v_i) + Σ_i Z_i ,                  (3)

D0 = Σ_i c_i J_i [ (1 − x_i*) E(w_i) + x_i* E(s_i) ] ,

Z_i = c_i x_i* h_i^∞ [ H(ρ_i) − H(ρ_i s_i/v_i) ]   mit ρ_i = h_i/h_i^∞ ,   falls h_i^∞ > 0   (für ρ_i = 0 als Grenzwert der Klammer),
Z_i = c_i x_i* h_i (1 − s_i/v_i)                                         ,   falls h_i^∞ = 0 .
```

*Herleitung.* Für eine Stadt ist die Ableitung c_i[ x_i\*F_i(1 − s_i/v_i) + J_i(1 + ln s_i − v_i) ] minus die Glieder mit D0 und (1 − x_i). Das ist die Rechnung in `entropy_city`, die Kraft F_i geht dort nur linear ein. Setze J_i = ΣM_ij + x_i\*h_i^∞ ein. Mit φ(r) = r − ln r = 1 + H(r) wird der Beitrag von Stadt j zu M_ij[ −H(s_i v_j/v_i) + φ(v_j) − φ(v_i) ], der des Zustroms zu x_i\*h_i^∞[ −H(ρ_i s_i/v_i) + H(ρ_i) − H(v_i) ] oder, bei h_i^∞ = 0, zu Z_i/c_i. Nach dem Summieren steht vor jedem H(v_i) genau −S_i, die Konstanten heben sich auf. ∎ (3)

*Folgerung.* Sobald ρ_i > 0 ist, gilt

```
V' ≤ − D0 + ε(t) ,   ε(t) = Σ_(h_i^∞>0) c_i x_i* h_i^∞ H(h_i/h_i^∞) + Σ_(h_i^∞=0) c_i x_i* h_i   →   0 .                    (4)
```

*Schluss.* D0 ist stetig auf dem kompakten Raum aller Zustände, auch am Rand (E(0) = 1). D0 = 0 heißt x = x\*, z = z\*, also Zustand e. Sei κ > 0. Außerhalb der Menge {V < κ}, die eine Umgebung von e ist, gilt D0 ≥ d mit einem d > 0. Ab einem Zeitpunkt ist ε < d/2. Solange V ≥ κ ist, fällt V also mindestens mit Rate d/2. V ist ≥ 0, gelangt daher unter κ und kommt nie wieder darüber. Das gilt für jedes κ, also V → 0 und der Verlauf läuft gegen e.
*Eindeutig:* Ein zweites Gleichgewicht mit y > 0 wäre ein konstanter Verlauf, der gegen e läuft. ∎

**Warum die üblichen Fallen hier nicht greifen:** ε muss nur gegen 0 gehen, nicht integrierbar sein. Eine Untergrenze für y braucht man nicht. Dass der Verlauf bei R0(C) > 1 am Zustand ohne Infektion hängen bleibt, ist ausgeschlossen, weil V dort unendlich wäre.

## 4. Beweis des Satzes

**Wer infiziert wird.** Für t > 0 ist x > 0 überall (δ > 0) und y_i > 0 genau für i ∈ A(B). In A(B) ist dann auch z_i > 0. Ein Teil liegt ganz in A(B) oder ganz außerhalb.

**1.** Ordne die Teile so, dass Ansteckung nur von früheren auf spätere geht, und zeige der Reihe nach, dass C gegen e^T läuft. Der Zustrom h_i = Σ_(j früher) W_ij y_j konvergiert, weil die früheren Teile konvergieren.
- C außerhalb von A(B): y = 0 immer, z geht gegen 0.
- C in A(B), h^∞ = 0, R0(C) ≤ 1: Lemma 1. Kein früherer Nachbar liegt in T, also C nicht in T.
- C in A(B), h^∞ ≠ 0 oder R0(C) > 1: Lemma 2. Hier liegt C in T: h^∞ ≠ 0 heißt gerade, dass eine Stadt aus T eine aus C direkt ansteckt. ∎

Der Grenzzustand hängt nur von T ab, denn jeder Teil hat zu gegebenem h^∞ genau einen.

**2.** Ein Gleichgewicht ist ein konstanter Verlauf, nach 1 also gleich e^(T(B)) mit seiner eigenen Menge B.

**3.** Bei R0 ≤ 1 ist kein Teil selbsttragend.

**4.** *Stabil:* Wieder Teil für Teil. Außerhalb von T_max ist R0(C) ≤ 1 und h^∞ = 0, also (2). In T_max ist V nahe e anfangs klein und ε(t) klein, solange die früheren Teile nahe an ihrem Grenzwert bleiben. Nach (4) kann V eine kleine Schranke κ dann nicht überschreiten.
*Instabil:* Ist T ≠ T_max, liegt ein selbsttragender Teil C außerhalb von T, und kein früherer Teil steckt ihn in e^T an. Beliebig wenige Infizierte in C genügen, dann läuft der Verlauf nach 1 in ein anderes Gleichgewicht. ∎

**Zahl der Gleichgewichte:** so viele, wie es Mengen T(B) gibt. Sind k selbsttragende Teile vorhanden, die einander nicht erreichen, sind es 2^k, eines davon ohne Infektion. Bilden sie eine Kette, sind es k + 1.

**Zusatz, lebenslange Immunität (δ_i = 0) in manchen Städten.** (1) hat keine Geburten. In solchen Städten ist γ_i∫y_i dt = z_i(∞) − z_i(0) ≤ 1, also stirbt die Infektion dort immer aus, auch bei dauerndem Zustrom. Für die übrigen Städte sind sie nur ein Zustrom, der gegen 0 geht. **Für die Konvergenz** (Punkt 1, Punkt 3 und der letzte Satz von Punkt 4) gilt der Satz für die übrigen also, als wären sie gestrichen. Nur A(B) muss man im ganzen Netz bestimmen, denn der erste Funke kann durch sie hindurch kommen (nicht aber durch eine Stadt mit δ_i = 0, in der am Anfang alle immun sind). Wie viele dort am Ende immun sind, hängt vom Start ab.

**Für die Stabilität in Punkt 4 gilt das nicht.** Beispiel (von der Gegenlese gefunden, `spark.py`): Stadt D hat R0 = 3, δ = 0 und nur Empfängliche, und sie steckt K an (eigenes R0 = 0,5, δ = 0,1). Ohne D wäre „keine Infektion“ in K stabil. Mit D löst jeder noch so kleine Funke in D einen vollen Ausbruch aus: x + y − (ln x)/3 bleibt dort gleich, also erreicht y in D mindestens 1 − (1 + ln 3)/3 ≈ 0,30. K wird mitgerissen, im gerechneten Beispiel (W_KD = 2) sind dort bis zu 28 Prozent zugleich infiziert. Danach stirbt die Infektion aus, wie behauptet.

## 5. Geminis Einschätzung, nachgeprüft

Der Text lag erst vor, als Satz, Lemmas und Programme oben schon entworfen waren. Er ist keine unabhängige Bestätigung des Beweises, weil er nur die Aufteilung nennt.

| [Gemini] | Befund hier |
|---|---|
| Folgt nicht als fertiger Baustein, zwei zusätzliche Bausteine | **Stimmt.** Hier sind es Lemma 1 (Zustrom gegen 0, R0(C) ≤ 1) und Lemma 2 (alle übrigen Fälle) |
| Regel: C bleibt infiziert, wenn ein früherer Teil infiziert bleibt, oder wenn C von einem anfangs infizierten Teil erreichbar ist und R0(C) > 1 | **Stimmt**, gleich T(B), wenn „früher“ heißt, dass jener Teil C erreicht |
| Falle R0 = 1 davor: Zustrom fällt nur wie 1/t, nicht integrierbar | **Stimmt** (`critical.py`: Abstand wie 1/t, hinter mehreren solchen Teilen noch langsamer). Stört Lemma 1 und 2 nicht |
| Falle: Verlauf könnte am instabilen Zustand ohne Infektion hängen bleiben | richtig benannt, durch V ausgeschlossen |
| Falle: Stadt ohne eigene Ansteckung | richtig benannt, sie ist ein Teil mit R0 = 0 und in beiden Lemmas enthalten |
| Falle: lebenslange Immunität, dort stirbt die Infektion trotz Zustrom aus | **Stimmt** im Modell ohne Geburten, siehe Zusatz. Mit Geburten ist es anders |
| „Thieme/Markus-Argument“ nötig | nicht nötig, (4) genügt |
| Solche Modelle seien „nach demselben Muster bekannt (z. B. Taiwanese J. Math. 19(5), 2015)“ | **Der Beleg passt nicht.** Tang, Teng und Jiang setzen Irreduzibilität voraus (Bedingung (7), S. 1512, nach unserer Volltextlesung in `literatur/2026-12-22_tang-teng-jiang.md`; heute war das PDF von hier aus nicht erreichbar). Der Sache nach stimmt es für andere Arbeiten, siehe Abschnitt 6 |
| Lean-Aufwand gering bis mittel, Neuheit niedrig bis mittel | decken sich mit unserer Schätzung |
| Eintrag 1 enthält den Fall ohne zusätzliche Sterblichkeit ohne Bedingung | stimmt (`threshold_basic`), für zusammenhängende Netze |

## 6. Wurde das schon gezeigt?

Begrenzte Suche am 26.12.2026. [T] einschlägige Seiten des Volltexts gelesen, [A] nur Auszug.

- **Du und Li 2014**, Physica D 286–287, 32–42 [T]: **das Schema ist dort veröffentlicht.** Theorem 2.3: Hat jeder Teil mit festem Zustrom ein Gleichgewicht, das alle positiven Verläufe anzieht (dort Annahme (A3)), dann laufen alle positiven Verläufe des ganzen Netzes gegen dasselbe Gleichgewicht. Angewandt auf SEIR-Modelle mit **lebenslanger** Immunität und Geburten. Nachlassende Immunität kommt in den gelesenen Seiten nicht vor.
  Auch die Gleichgewichte sind dort beschrieben: Jeder Teil ist ganz infiziert oder ganz frei, und die Infektion setzt sich in alle erreichbaren Teile fort (Theorem 2.4, Propositionen 2.5 bis 2.7). Zu jedem Muster gehört höchstens ein Gleichgewicht (2.8). Der Grenzzustand ist das mit den meisten infizierten Teilen, hier e^(T_max) (2.9, 3.7). R0 des Netzes ist das größte R0 der Teile (3.3). 3.8 sagt, wann am Ende alle Teile infiziert sind.
  Starts, bei denen manche Städte nicht infiziert sind, behandeln diese Sätze nicht. Sie folgen aber, indem man alles außerhalb von A(B) weglässt. **Neu gegenüber Du und Li ist also im Wesentlichen (A3) für SIRS (Lemma 1 und 2)**, dazu die Aussage, welche Gleichgewichte stabil sind.
- **Khanafer, Başar, Gharesifard**, arXiv 1407.6076 [T]: Ähnliches für SIS (keine Immunität), Teil für Teil mit Zustrom, aber nur für Starts mit Infizierten in jedem Teil (Theoreme 5 und 6, Corollary 1). Eine vollständige Liste der Gleichgewichte steht dort nicht: Bei zwei selbsttragenden Teilen fehlt in Theorem 5 (i) der Zustand, in dem nur der zweite infiziert ist.
- **Zhou Linhua**, Vortrag über SIR in schwach zusammenhängenden Netzen [A].
- **Gatti und Como** v2, Abschnitt VI: „extending the analysis to non-connected networks“ als künftige Richtung.
- Für SIRS mit beliebigen Raten in solchen Netzen fanden wir nichts. Das heißt nicht, dass es neu ist: Wer den Satz für zusammenhängende Netze und das Schema von Du und Li kennt, kommt darauf.

## 7. Was fehlt, Aufwand

**Von Hand:** nichts Offenes bekannt. Für das größere Modell (zwei Stadien, Impfung) steht die Konvergenz in Satz D von `netzsatz-reisende`. Ob (3) und (4) sich auf den gemeinsamen Hauptsatz mit Sättigung und Sterberaten übertragen, ist nicht geprüft.

**In Lean,** nur Modell (1), geschätzt und nicht ausprobiert:

| Baustein | Zeilen | Vorhanden |
|---|---|---|
| (3) und (4) mit Zustrom | 200 bis 250 | `entropy_city`, `entropyVdot_eq` als Vorlage |
| Gewichte mit S ≥ 0 | 50 | `exists_balancing_weights`, mit einer gedachten Stadt für den Zustrom |
| Gleichgewicht bei h^∞ ≠ 0 | 100 | Muster in `Dynamics/Equilibrium.lean` |
| Schluss aus V' ≤ −D0 + ε | 100 | neu, kurz |
| Lemma 1 mit Zustrom | 100 | `exists_subinvariant_vector`, `dy_le_of_max`; beide verlangen Irreduzibilität. Eine einzelne Stadt mit W_ii = 0 ist in Lean nicht irreduzibel und braucht hier und bei den Gewichten einen eigenen Fall |
| Teile, Reihenfolge, wer infiziert wird | 200 bis 250 | neu, der lästigste Teil |
| Aussagen 2 und 4 (alle Gleichgewichte, Stabilität) | 150 bis 250 | teils `stable_of_antitone` |

Zusammen 900 bis 1.100 Zeilen, ohne die letzte Zeile (Punkte 2 und 4) 750 bis 850. Die Gegenlese hält eher den oberen Rand für wahrscheinlich. Zum Vergleich: `Global/`, `Dynamics/` und `Threshold/` haben zusammen rund 2.300 Zeilen. Ideen fehlen nach heutigem Stand keine.

**Empfehlung:** als eigener Eintrag nicht, dafür ist es zu nah an Bekanntem. Als Ergänzung einer späteren Fassung von Eintrag 1 lohnt es sich: Es beantwortet eine Richtung, die Gatti und Como selbst nennen, und erklärt, was R0 > 1 in solchen Netzen noch bedeutet. Erst nach der Altersstruktur.

## 8. Nachgerechnet

`sh run_all.sh`, rund eine Minute auf vier Kernen, Ausgaben in `results/`. Programme vom Verfasser des Beweises. Simulationen sind ein Hinweis, kein Beleg.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `identity.py` | (3) und (4) direkt aus dem Modell, 60 Stellen, 300 Teile mit 1 bis 4 Städten, je 40 Zustände, Zustrom bis zum Zehnfachen und Zehntel des Grenzwerts | Abweichung unter 10^(−49), (4) nie verletzt | falsche Gewichte 1/J: (4) in 9 von 150 Teilen verletzt |
| `limits.py` | Satz 1: Vorhersage nur aus B, 180 Zufallsnetze mit 2 bis 5 Teilen, 720 Läufe, auch Starts ohne Empfängliche | größter Abstand 4,3·10^(−7) | „nur anfangs infizierte Teile zählen“: 88 Läufe falsch; „ohne Zustrom“: 261 falsch |
| `critical.py` | Ketten mit R0 genau 1 am Anfang | Abstand geht gegen 0, bei einem, zwei, drei solchen Teilen hintereinander etwa wie 1/t, 1/√t, t^(−1/4) (alles mit δ = 1) | keine |
| `lifelong.py` | Zusatz mit δ = 0, 156 Läufe | größter Abstand 4,7·10^(−7) | in 12 Läufen kam der Funke nur durch andere Städte |
| `spark.py` | Gegenbeispiel zur Stabilität bei δ = 0 | Ausbruch gleich groß bei Start 10^(−4) bis 10^(−8) | D zu 80 Prozent immun: kein Ausbruch |
| `example.py` | Beispiel in Abschnitt 2 | stimmt | |

In `limits.py` liegt R0 der Teile nie zwischen 0,85 und 1,15, weil es dort sehr langsam wird. In 6 Läufen war zehnmal so viel Zeit nötig.

## 9. Schwache Stellen, für den Leser

1. Zweimal auf (3) schauen: Der Fall h_i^∞ = 0 mit h_i(t) > 0 in einer Stadt und h_k^∞ > 0 in einer anderen Stadt desselben Teils kommt vor. In `identity.py` ist er enthalten, aber nur mit h_i(t) = 0 oder h_i(t) ≤ 1.
2. Stabilität in Punkt 4 ist hier nur bewiesen. Gerechnet hat sie die Gegenlese (`pruefungen/code/pr-296/equilibria.py`), ohne Widerspruch.
3. Der Zusatz mit δ = 0 ist knapp begründet.
