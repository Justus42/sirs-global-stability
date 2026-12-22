# Literaturwache vom 22.12.2026 (Stufe 0)

**Frage:** Ist die Vermutung von Gatti und Como noch offen, und was ist schon bewiesen?

**Antwort:** Nach dieser Suche ist sie offen. Gefunden wurde weder ein Beweis noch ein Gegenbeispiel noch eine
laufende Lean-Arbeit dazu. Das schließt eine übersehene Arbeit nicht aus (Lücken unten).
Für zwei Städte decken die im Volltext gelesenen Arbeiten zwei Teilfälle ab. Ob es mehr sind, ist unklar: Yang u. a. 2017
konnte nicht gelesen werden und könnte weitere Fälle enthalten. Der allgemeine Zwei-Städte-Fall ist nach dieser Suche offen.

Leseart: **[V]** im Volltext gelesen, **[A]** nur Abstract oder Suchauszug, **[Z]** nur Zweitquelle.
Dies ist eine Literaturübersicht, kein Prüfurteil. Die Beweise der Arbeiten wurden nicht geprüft.

## 1. Vermutung und Modell am Original [V]

Gatti, Como, arXiv 2604.21065: v1 vom 22.4.2026, **v2 vom 18.9.2026** (neueste Fassung). Beide gelesen.

| Punkt | Original (v2) | `ZIEL.md` |
|---|---|---|
| W | nichtnegativ, irreduzibel, nicht symmetrisch verlangt | gleich |
| γ, δ | je Stadt positiv und konstant, frei verschieden | gleich |
| Startwerte | X = {x, y, z ≥ 0, x + y + z = 1}, y(0) ≠ 0 | gleich |
| R0 | Spektralradius von diag(γ)^(-1) W | gleich |
| Vermutung | Einzugsgebiet des endemischen Gleichgewichts ist X ohne {y = 0} (Abschnitte IV.B und V) | gleich |

Keine inhaltliche Abweichung. Vier Ergänzungen:

- Die Vermutung steht im Fließtext, nicht als nummerierte Aussage. Der Schluss nennt als Ziel „almost
  global asymptotic stability“. Das ist schwächer formuliert als die Vermutung in IV.B und V.
- Die Frage ist älter als 2026. Lin und So nennen sie schon 1993 ein herausragendes ungelöstes Problem, für ein
  Modell, das unseres enthält.
- Der bewiesene Rang-eins-Fall erlaubt **verschiedene δ_i**. Nur γ muss gleich sein. Der Fließtext von v1
  verlangte irrtümlich auch gleiche δ, Proposition 2 selbst schon damals nicht.
- Lin und So werden von Gatti und Como nicht zitiert. Muroya u. a. kamen erst in v2 dazu.

## 2. Bekannte Ergebnisse

### Gatti und Como 2026 [V]

- **Theorem 2:** R0 ≤ 1: Das krankheitsfreie Gleichgewicht ist global asymptotisch stabil. Funktion:
  V = v^T diag(γ)^(-1) y mit linkem Perron-Vektor v, dazu LaSalle.
- **Corollary 1, Theorem 3:** R0 > 1: Es gibt genau ein endemisches Gleichgewicht, und es ist **lokal** stabil.
  Methode: Schur-Komplement und Gershgorin. Gilt für alle W, γ, δ aus dem Modell.
- **Proposition 2 (Anhang VII):** **Global** stabil, wenn W = a b^T mit a, b > 0, alle γ_i = g, δ beliebig positiv,
  R0 = a^T b / g > 1. Mit h(y) = b^T y und h* = h(y*):

  ```
  V  = Σ b_i/(2x_i*) (x_i−x_i*)² + Σ δ_i b_i/(2 g x_i*) (z_i−z_i*)² + h − h* − h* ln(h/h*)
  V' = −Σ a_i b_i h/x_i* (x_i−x_i*)² − Σ δ_i b_i (g+δ_i)/(g x_i*) (z_i−z_i*)²
  ```

  Nach eigener Angabe angepasst aus Li, Tsai, Yang 2014.

### Lin und So 1993 [V]

J. Austral. Math. Soc. Ser. B 34, 282–295, doi 10.1017/S0334270000008900. Modell mit Gruppengrößen N_i und
Geburts- und Sterberate b_i ≥ 0. Mit b_i = 0, N_i = 1, λ_ij = W_ij, κ_i = δ_i sind die Gleichungen genau
unsere. Alle Sätze der Arbeit setzen aber vier Annahmen voraus (S. 283). (H1) bis (H3) sind in unserem Modell erfüllt.
**(H4) ist eine echte Zusatzbedingung:** W_ij = 0 genau dann, wenn W_ji = 0. Ansteckung zwischen zwei Städten ist also
entweder in beide Richtungen möglich oder gar nicht. Bei zwei Städten folgt das aus der Irreduzibilität. Ab drei Städten
schließt es einseitige Verbindungen aus, etwa einen gerichteten Ring.

- **Theorem 3.4:** Bei irreduziblem W, (H4) und R0 > 1 ist das System gleichmäßig persistent: Für y(0) ≠ 0 bleiben alle Anteile
  auf Dauer über einer festen positiven Schranke. Als Baustein nutzbar für n = 2, ab n = 3 nur mit (H4).
  Der Prüfer sieht im Beweis für irreduzibles W keine Stelle, die (H4) erkennbar benutzt. Das müsste vor einer Verwendung
  ohne (H4) ausgeführt werden.
- **Theorem 4.1:** Global stabil, wenn jede Stadt schon allein endemisch ist (W_ii > γ_i), (H4) gilt
  und alle W_ij mit i ≠ j „hinreichend klein“ sind. **Eine Zahl für „klein“ steht nicht da.**
  Funktion, in unserer Schreibweise und bis auf den Faktor 2:

  ```
  V = Σ (γ_i/W_ii) (y_i − y_i* − y_i* ln(y_i/y_i*)) + Σ (z_i−z_i*)²/2
  ```

  Methode: Störung des entkoppelten Falls, die Schranke nahe y = 0 kommt aus der Persistenz.

### Muroya, Enatsu und Kuniya 2013 [A, Z, vom Prüfer im Volltext gelesen]

Nonlinear Anal. RWA 14, 1693–1704. Mehrgruppen-SIRS **mit Geburten und Todesfällen**. Lyapunov-Funktion ohne
Graphentheorie. **Theorem 1.1**, vom Prüfer in der Autorenfassung gelesen (`www.rs.tus.ac.jp/yenatsu/achievement/nonrwa_0613.pdf`,
Fundstelle: `pruefungen/pr-003.md`, Punkt P5, Pull Request 6): Global stabil, wenn die Kontaktmatrix B irreduzibel ist,
μ_k1 ≤ min(μ_k2, μ_k3), eine modifizierte Reproduktionszahl über 1 liegt **und**

```
(1.9)  μ_k1 S_k* − δ_k R_k* ≥ 0  für alle k
```

Dabei ist δ_k laut Prüfer der Immunitätsverlust. Die μ_k1, μ_k2, μ_k3 lese ich als Sterberaten der Empfänglichen,
Infizierten und Immunen und B als Kontaktmatrix (nicht am Original bestätigt).
Ich selbst konnte die Datei nicht abrufen (Verbindung bricht ab, zuletzt am 22.12.2026 um 07:44 UTC).
Ottaviano u. a. (Theorem 15, Remark 3) [V] geben die Bedingung für ihr Modell als μ_i S_i* ≥ γ R_i* an (dort
μ Geburts- und Sterberate, γ Immunitätsverlust) und nennen sie dieselbe wie bei Muroya u. a.

Folge: Ohne Geburten und Todesfälle (μ = 0) ist diese Bedingung **nie** erfüllt, weil R_i* > 0. Das passt zu Gatti und Como,
die das Ergebnis für ihr Modell als nicht anwendbar bezeichnen [V].

### Yang, Draief und Yang 2017 [A, Z]

Math. Methods Appl. Sci. 40, 1396–1413, doi 10.1002/mma.4061. Knotenbasiertes SIRS mit verschiedenen Raten.
Laut Abstract Existenz und Eindeutigkeit bei zusammenhängendem Netz und „a set of sufficient conditions“ für globale
Stabilität. Laut Gatti und Como: endliches **ungerichtetes** Netz, Zusatzbedingungen an Netz und Raten. **Die genauen
Bedingungen sind ungeklärt.** Ob sie Zwei-Städte-Fälle abdecken, ist deshalb offen.

### Yang, Draief und Yang 2015 [V, nachgetragen am 22.12.2026]

„The Impact of the Network Topology on the Viral Prevalence: A Node-Based Approach“, PLoS ONE 10(7), e0134507,
[doi 10.1371/journal.pone.0134507](https://doi.org/10.1371/journal.pone.0134507). Hinweis von Justus, Volltext laut PubMed
Central (PMC4519130), eine Korrektur betrifft nur Abbildung 1. Ältere Arbeit derselben Autoren, **anderes Modell** (SLBS): empfänglich, latent (l), ausgebrochen (b).
Beide befallenen Zustände stecken an, beide heilen direkt zu „empfänglich“, eine Immunität gibt es nicht.

- **Voraussetzungen:** einfacher ungerichteter Graph ohne isolierte Knoten, Adjazenzmatrix A, für alle Knoten **gleiche**
  Raten, β1 > β2, γ2 > γ1. Schwellen: R_0 = (α+γ1)γ2/(β1γ2+β2α) und R_1 = γ1/β1, verglichen mit dem größten Eigenwert λ von A.
- **Theorem 1 und 2:** λ < R_0: Der virusfreie Zustand ist lokal und global asymptotisch stabil. λ > R_0: Er ist instabil.
- **Theorem 3:** λ < R_1: Aussterben exponentiell schnell. **Theorem 5:** hinreichende Bedingung für das Aussterben über die Knotengrade.
- **Theorem 4:** λ > R_0: Die Summe aller l_i + b_i bleibt auf Dauer über einer positiven Schranke (Persistenz).
- **Methode:** Linearisierung, ein Lemma mit positivem Eigenvektor (Lemma 2 dort), Vergleichssystem.

**Kein Satz zum endemischen Gleichgewicht**, weder Existenz noch Stabilität. Die Arbeit deckt deshalb **keinen**
Zwei-Städte-Fall unserer Vermutung ab.

Setzt man formal β2 = 0 und γ1 = 0, entsteht unser Modell mit W = β1·A, γ_i = α, δ_i = γ2. Auch dann bliebe es bei
Aussagen über Aussterben und Persistenz, die Lin und So sowie Gatti und Como allgemeiner haben. Der Beweis von Theorem 2
trägt dafür nicht unverändert, weil die Matrix B dann nicht mehr irreduzibel ist. Theorem 4 wäre für Starts mit y = 0, z ≠ 0
sogar falsch (eigene Überlegung, ungeprüft).

### Weitere

| Arbeit | Ergebnis | Bezug zu unserem Modell |
|---|---|---|
| Hethcote, Thieme 1985, Math. Biosci. 75 [Z] | endemisches Gleichgewicht eindeutig und lokal stabil | nur lokal |
| Li, Tsai, Yang 2014, CNSNS 19, 1042–1054 [A]; Chen, Sun 2014, Physica A 410 [Z] | global stabil bei R0 > 1, heterogene Netze | laut Gatti und Como effektiv Rang eins |
| Liu, Wei, Zhang, arXiv 1803.03755 [A, Sätze gelesen] | global stabil, wenn der Hemmfaktor α groß oder klein genug ist | andere Infektionsrate, Rang eins |
| Muroya, Kuniya 2014, Appl. Math. Lett. 38, 73–78 [A] | neue hinreichende Bedingung bei großen Raten, monotone Iteration statt Lyapunov | Modell mit Geburten, Bedingung ungeklärt |
| Ottaviano, Sensi, Sottile, arXiv 2202.02993 [V, Abschnitt 5.2] | SAIRS mehrerer Gruppen, global unter der Bedingung oben | ohne Geburten und Impfung nicht erfüllbar |
| „Analysis of a multigroup SIRS model …“, doi 10.1007/s12190-026-02864-2, 2026 [A] | global bei d_i S_i* − ξ_i R_i* ≥ 0 | dieselbe Art Bedingung |
| Earn, McCluskey, PNAS 2025, arXiv 2512.11003 [V, in Teilen] | global stabil für viele Modelle mit einer Sorte Empfänglicher | schließt Rückkehr zu „empfänglich“ aus, also kein SIRS |

Periodische Verläufe in neuen SIRS-Arbeiten (etwa arXiv 2609.38874) [A] beruhen auf nichtlinearer Infektionsrate. Sie
sind kein Gegenbeispiel.

## 3. Was ist bei zwei Städten schon abgedeckt?

| Fall (n = 2, R0 > 1) | Stand |
|---|---|
| W11·W22 = W12·W21, alle Einträge positiv, γ1 = γ2, δ1 und δ2 beliebig | global, Gatti und Como, Prop. 2 |
| W11 > γ1, W22 > γ2, W12 und W21 positiv und „hinreichend klein“ | global, Lin und So, Thm 4.1, ohne Zahl |
| Rang eins, aber γ1 ≠ γ2 | kein Ergebnis gefunden |
| γ1 = γ2, aber W nicht Rang eins | kein Ergebnis gefunden, außer bei schwacher Kopplung |
| eine Stadt allein nicht endemisch, W nicht Rang eins | kein Ergebnis gefunden |
| zwei identische Städte mit beliebiger symmetrischer Kopplung | kein Ergebnis gefunden |

Vorbehalt: Yang u. a. 2017 (nicht die Arbeit von 2015) könnten für symmetrisches W weitere Fälle abdecken.

**Folgen für Stufe 1:**

1. Neu wäre schon eine Bedingung B mit **ausdrücklichen Zahlen**, sofern sie über Rang eins mit gleichem γ hinausgeht.
2. Die Funktion von Gatti und Como passt **nicht** in die Bauform aus `ZIEL.md`, Punkt 1. Sie nutzt einen Logarithmus der
   Summe b^T y statt einzelner Logarithmen je Stadt.
3. Numerischer Hinweis, ungeprüft: In 500 zufälligen Fällen mit n = 2, Rang eins und gleichem γ stimmte die Formel für V'
   aus Prop. 2 auf etwa 10^(-11), und V' war an allen 10.000 Zufallszuständen negativ. Die Gewichte aus `ZIEL.md`,
   Punkt 2, gaben am kritischen Zustand aus Punkt 3 in 494 von 500 dieser Fälle V' > 0. Sie versagen also offenbar auch
   dort, wo die Vermutung schon bewiesen ist. Als Positivkontrolle taugt der Rang-eins-Fall deshalb nur mit der
   Funktion von Gatti und Como. Der Code dieser Stichprobe ist nicht abgelegt. Der Prüfer hat unabhängig und exakt
   nachgerechnet, mit demselben Schluss (`pruefungen/code/pr003_rank_one.py`, Pull Request 6). Eine gemeinsame Bauform sollte den gekoppelten Logarithmus enthalten.

## 4. Suchwege

Alle Suchen am 22.12.2026.

- **arXiv:** Abstract-Seite und beide Fassungen. API-Abfragen zu SIRS mit global, stability, network, Lyapunov, endemic,
  waning immunity, dazu Autor Como, meist ab April 2026. Die Autorensuche lieferte nichts, auch die bekannte Arbeit nicht,
  und zählt deshalb nicht.
- **Zitate:** Semantic Scholar nennt eine zitierende Arbeit (Alutto u. a., Netzwerk-SIR, arXiv 2309.14583), keine Lösung.
- **alphaXiv und Websuche:** Beweis, Gegenbeispiel, Hopf-Verzweigung, Mehrgruppen-SIRS, jede Teilarbeit einzeln.
- **Palomar** (3.770 Einträge): „SIRS“, „endemic equilibrium“, „LaSalle“, „waning immunity“ ohne Treffer. „epidemic“, „SIR“
  und „Lyapunov“ nur mit fremden Themen.
- **GitHub** (Repo- und Code-Suche): kein Projekt zu dieser Vermutung außer diesem. Es gibt Lean-Formalisierungen anderer
  Arbeiten in `google-deepmind/formal-papers-*`, darunter SIRS für **eine** Population (arXiv 2304.12864, Dateien
  `EndemicLyapunov.lean`, `EndemicGlobal.lean`) und Netzwerk-SIR (arXiv 2309.14583, `NetworkBasic.lean`). Nur Dateinamen
  und Suchauszüge gesehen. Für die Lean-Arbeit in Stufe 0 und 1 lohnt ein Blick.

**Lücken:** Google Scholar, MathSciNet und zbMATH wurden nicht durchsucht. Nicht im Volltext verfügbar: Muroya u. a. 2013
(vom Prüfer gelesen), Yang u. a. 2017 (TU Delft: nur auf dem Campus oder
unter Sperrfrist), Muroya und Kuniya 2014, Li u. a. 2014, Chen und Sun 2014 sowie die Übersicht „Stability of
epidemic models with waning immunity“, SUT J. Math. 50 (2014), 205–245 (Hinweis des Prüfers). Am wichtigsten ist Yang u. a. 2017. Auch Justus hat keinen Volltext. Die Lücke bleibt offen.
