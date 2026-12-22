# Literaturwache vom 22.12.2026, Runde 2: Schwelle für schnellen Immunitätsverlust

**Frage:** Sind die Sätze des Projekts für schnellen Immunitätsverlust schon bekannt? Modell wie in `ZIEL.md`, ohne Geburten und Todesfälle, W nichtnegativ und
irreduzibel, R0 > 1, Start mit y(0) ≠ 0.

**Nachtrag vom selben Tag:** Muroya und Kuniya 2014 liegt jetzt im Volltext vor (von Justus bereitgestellt, nicht im Repo). Die Urteile sind danach neu gefasst.

| Aussage des Projekts | Urteil |
|---|---|
| **δ_i > γ_i** in jeder Stadt, beliebig viele Städte | **im Kern bekannt.** Der Satz steht 2014 für das Modell mit Geburten und Todesfällen. Ohne sie steht er dort nicht, sein Beweis lässt sich aber übertragen [E]. **Nicht als neu bezeichnen** |
| **δ_i = γ_i** (Gleichheitsfall) | von der Arbeit nicht abgedeckt, ihr Beweis versagt dort |
| **Bedingung S** (Pull Request 14), soweit eine Stadt δ_i ≤ γ_i hat | von der Arbeit nicht abgedeckt |
| **¾-Regel**, zwei Städte, soweit eine Stadt δ_i ≤ γ_i hat | von der Arbeit nicht abgedeckt |
| **Q-Bedingung** (Bedingung B in `stufe1/klassisch/SATZ.md`), zwei Städte, soweit eine Stadt δ_i ≤ γ_i hat | von der Arbeit nicht abgedeckt |

„Nicht abgedeckt“ heißt: nicht in dieser Arbeit und in der übrigen Suche nicht gefunden. Das heißt nicht „neu“. Bedingung S, die ¾-Regel
und die Q-Bedingung schließen auch Netze mit δ_i > γ_i in jeder Stadt ein. Für diese Netze ist das Ergebnis im Kern bekannt.

Leseart: **[V]** im Volltext gelesen, **[A]** nur Abstract oder Suchauszug, **[E]** eigene Überlegung, ungeprüft. Kein Prüfurteil.

## 1. Beliebig viele Städte: Was schon veröffentlicht ist

**Muroya, Kuniya 2014 [V].** Appl. Math. Lett. 38, 73–78, doi 10.1016/j.aml.2014.07.005. Modell (1.1), in der Schreibweise der Arbeit:

```
S_k' = b_k − μ_k1 S_k − S_k Σ_j β_kj I_j + δ_k R_k
I_k' = S_k Σ_j β_kj I_j − (μ_k2 + γ_k) I_k
R_k' = γ_k I_k − (μ_k3 + δ_k) R_k
```

b_k Geburten, γ_k Genesung, δ_k Immunitätsverlust, μ_k1, μ_k2, μ_k3 Sterberaten von S, I, R. Das bestätigt die bisher unbestätigte Lesart
dieser Raten im ersten Bericht.

**Voraussetzungen (Assumption 1):** b_k, γ_k und alle drei Sterberaten **positiv**, δ_k ≥ 0, μ_k1 ≤ min(μ_k2, μ_k3), β_kj ≥ 0, Matrix (β_kj) irreduzibel.
Startwerte S, I, R > 0. Schwellenwert R̃0 = ρ(β_kj S_k0/(μ_k2 + γ_k)) mit S_k0 = b_k/μ_k1.

**Theorem 3.1 (S. 78).** Ist R̃0 > 1, dann ist das endemische Gleichgewicht global asymptotisch stabil, wenn

- (i) μ_k2 + γ_k < 2μ_k1 für alle k, bei beliebigem δ_k ≥ 0, oder
- (ii) μ_k2 < 2μ_k1 ≤ μ_k2 + γ_k und **δ_k > (γ_k/(2μ_k1 − μ_k2) − 1)·μ_k3** für alle k.

Sind in jeder Gruppe die drei Sterberaten gleich μ_k, dann heißt (ii) einfach **δ_k + μ_k > γ_k** [E, Umformung]. Das passt zu Theorem 4.6 der Übersicht unten.

- **Abweichung im Druck:** Theorem 1.1 (S. 74) fasst das Ergebnis zusammen und nennt als Schwelle μ_k3/(2μ_k1 − μ_k2) − 1. Der Beweis stützt nur die Fassung
  aus Theorem 3.1. Vermutlich ist es ein Druckfehler [E]. Zitiert werden sollte Theorem 3.1.
- **Kleine δ_k (Theorem A, übernommen aus der Arbeit von 2013):** global stabil, wenn μ_k1 S_k* ≥ δ_k R_k* für alle k.
- **Beweis:** Vergleich der oberen und unteren Grenzwerte (Lemmas 3.1 bis 3.4), dann Auswahl der Gruppe mit dem größten Verhältnis. Das zeigt, dass alle
  Verläufe ins Gleichgewicht laufen. Die lokale Stabilität wird nicht eigens begründet [E].

**Übersicht SUT J. Math. 50 (2014), 205–245 [A].** Nakata, Enatsu, Inaba, Kuniya, Muroya, Takeuchi, doi 10.55937/sut/1424972727.
Nur Suchauszüge gesehen, sie zeigen:

- **Theorem 4.6:** Ist R0 > 1, η = 0 (keine Übersterblichkeit durch die Krankheit) und **δ > max{0, γ − 1}**, dann ist das endemische
  Gleichgewicht global asymptotisch stabil. Der Satz stammt laut Text aus [63, Corollary 1.1]. Vermutlich ist das Muroya, Enatsu,
  Nakata 2011, Nonlinear Anal. RWA 12, 1897–1910. Er steht im Abschnitt über Modelle mit **einer** Population.
- **Mehrere Gruppen:** „In [65], the monotone iterative method of [63] is extended to a multi-group SIRS model.“ [65] ist vermutlich
  Muroya und Kuniya 2014, die ihr Verfahren selbst als Ausbau der Arbeit von 2011 auf mehrere Gruppen beschreiben.

**Lesart [E]:** Die Zahl 1 ist wohl die auf 1 gesetzte Sterberate μ. Ohne diese Normierung hieße die Schwelle δ + μ > γ, wie bei Muroya und Kuniya mit
gleichen Sterberaten.

**Muroya, Kuniya, Enatsu 2015 [A].** DCDS-B 20, 3057–3091, doi 10.3934/dcdsb.2015.20.3057. Mehrgruppen-SIRS mit Verzögerung und
Rückfall. Laut Abstract ebenfalls eine Bedingung für kleine δ_k und, über monotone Iteration, eine für große δ_k.

### Gilt das ohne Geburten und Todesfälle?

**Der Satz von 2014, wie er dasteht: nein.** Geburten und Sterberaten müssen positiv sein, und S_k0 = b_k/μ_k1 sowie die Zwischenschritte teilen durch μ_k1.

**Sein Beweis: ja, für δ_i > γ_i, mit einer Ergänzung [E].** Bei gleichen Sterberaten steht vor der entscheidenden Differenz der Faktor γ_k/(μ_k + δ_k) − 1. Er bleibt
für μ_k = 0 sinnvoll und ist genau dann negativ, wenn δ_k > γ_k ist. Die Schranken für die Gesamtzahl (Lemma 3.1) entfallen, weil bei uns x_i + y_i + z_i = 1 ist.
Ausgeführt für unser Modell: Sei Y_i der obere und u_i > 0 der untere Grenzwert von y_i auf Dauer, c_i = γ_i/δ_i < 1. Dann ist

```
γ_i Y_i ≤ (1 − Y_i − c_i u_i)(W Y)_i,      γ_i u_i ≥ (1 − u_i − c_i Y_i)(W u)_i
```

Nimmt man die Stadt mit dem größten Verhältnis r = Y_i/u_i, dann ist (W Y)_i ≤ r (W u)_i. Daraus folgt (1 − c_i)(Y_i − u_i) ≤ 0, also Y = u.
Das gilt für jede Zahl von Städten und jedes irreduzible W.

**Die Ergänzung ist die Persistenz**, also u_i > 0. Die Arbeit hat sie nur für ihr Modell. Für unseres liefert sie Lin und So, Theorem 3.4, unter (H4). Ein Argument ohne (H4)
steht in Pull Request 14, von Hand und ungeprüft.

**Wo die Arbeit ohne Geburten und Todesfälle nichts liefert [E]:**

- **δ_i = γ_i:** Der Faktor ist 0, die Rechnung ergibt nur 0 ≤ 0. Auch der Satz selbst verlangt „größer“, nicht „größer oder gleich“.
- **δ_i < γ_i:** Der Faktor ist positiv, der Schluss fällt weg. Teil (i) verlangt γ_k < 2μ_k1 − μ_k2 und Theorem A verlangt μ_k1 S_k* ≥ δ_k R_k*. Beides ist ohne
  Sterberaten unerfüllbar.
- **Gemischte Fälle:** Die Bedingung muss in jeder Gruppe gelten. Bedingung S, die ¾-Regel und die Q-Bedingung lassen auch einzelne langsamere Städte zu.

**Folge:** Der Fall δ_i > γ_i ist eine Übertragung eines veröffentlichten Satzes. Eigenständig sein könnten der Gleichheitsfall, Bedingung S, die beiden
Zwei-Städte-Bedingungen unterhalb von γ_i und der andere Beweisweg ohne Persistenz samt Lean-Beweis. In jedem Text über diese Ergebnisse gehört Muroya und Kuniya 2014 zitiert.

## 2. Zwei Städte mit einer Schwelle unter γ_i: Was zu finden war

Kein Satz mit einer Schwelle unter γ, weder ¾ noch ein anderer Faktor, für zwei oder mehr Gruppen ohne Rang eins. Für **eine** Population
und für Rang eins mit gleichem γ ist globale Stabilität ohne Schwelle bekannt (`2026-12-22_literaturwache.md`). Muroya und Kuniya 2014 [V] enthält
ebenfalls keinen. Die Bedingungen für **kleine** δ_k bei Muroya u. a. sind ohne Sterberate nicht erfüllbar, das betrifft (1.9)
von 2013 und Theorem A von 2014. Für 2015 ist das nicht geprüft.

## 3. Nebenbefund: Die Bedingung von Yang, Draief und Yang 2017 ist teilweise geklärt

Ottaviano und Bonaccorsi, arXiv 1912.11287 [V, Abschnitte 1, 4 und Schluss], geben die Bedingung für **gleiche Raten** und einen ungerichteten Graphen mit
Adjazenzmatrix A wieder (dort Theorem 2). In unserer Schreibweise, mit W = β A, γ Genesung und σ Impfrate:

```
a)  γ > σ  und  λ_max(A) < (1/β) · min_i γ y_i*/(x_i*)² · min_i x_i*/(1 − x_i*)      oder      b)  γ = σ
```

- Ohne Impfung (σ = 0) fällt b) weg, weil γ > 0 ist.
- Die Autoren fanden kein Beispiel, das a) erfüllt, und zeigen, dass a) bei regulären Graphen nie gilt.
- **Eigene Überlegung [E]:** a) gilt bei gleichen Raten **nie**, für keinen zusammenhängenden Graphen. Sei m die Stadt mit dem größten x_i*. Dann ist
  λ_max(A) ≥ min_i (A y*)_i/y_i* = γ/(β x_m*). Die rechte Seite ist höchstens γ y_m*/(β x_m*(1 − x_m*)) < γ/(β x_m*), weil
  y_m* < 1 − x_m* ist. Numerischer Hinweis: 0 von 15.125 Zufallsgraphen mit 2 bis 6 Knoten erfüllten a) (Programm nicht abgelegt).
- **Folge:** Bei gleichen Raten und ohne Impfung deckt diese Bedingung keinen Fall ab, auch nicht bei zwei Städten. Für **verschiedene** Raten je Stadt
  ist der Wortlaut weiter unbekannt. Der Vorbehalt im ersten Bericht bleibt nur dafür bestehen.

Dieselbe Arbeit nennt die globale Stabilität für dieses Modell eine offene Frage, mit nur teilweisen Ergebnissen unter strengen Zusatzbedingungen.

## 4. Gatti und Como

arXiv 2604.21065: weiter v2 vom 18.9.2026, keine neue Fassung. Semantic Scholar nennt unverändert eine zitierende Arbeit (arXiv 2309.14583, Netzwerk-SIR), keine Lösung.

## 5. Suchwege und Lücken

22.12.2026. Websuche und alphaXiv zu: große δ, schneller Immunitätsverlust, δ > γ, Mehrgruppen- und Patch-SIRS, monotone Iteration,
fluktuierende Grenzwerte, Kontraktion, Schwelle ¾. arXiv nach Autoren und Stichworten: keine Vorabfassung von Muroya oder Kuniya. Semantic Scholar: die 20 zitierenden Arbeiten
von Muroya und Kuniya 2014 und die ersten 60 von Yang u. a. 2017, dazu die dort hinterlegten Zitatstellen. Keine gibt den Satz von 2014
wörtlich wieder, er stammt aus dem nachgereichten Volltext.

**Nicht gelesen, weil die Netzfreigabe fehlt.** Laut Semantic Scholar sind beide Volltexte frei zugänglich:

| Arbeit | Seite |
|---|---|
| Übersicht 2014 (SUT) | `projecteuclid.org` |
| Muroya, Kuniya, Enatsu 2015 | `www.aimsciences.org` |

Für die Urteile oben ist die Arbeit von 2015 die wichtigere Lücke: Sie nennt ebenfalls eine Bedingung für große δ_k, deren Wortlaut fehlt.

Google Scholar, MathSciNet und zbMATH wurden nicht durchsucht.
