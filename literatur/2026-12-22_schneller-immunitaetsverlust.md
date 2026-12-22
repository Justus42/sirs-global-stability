# Literaturwache vom 22.12.2026, Runde 2: Schwelle für schnellen Immunitätsverlust

**Frage:** Sind diese zwei Aussagen schon bekannt? Modell wie in `ZIEL.md`, ohne Geburten und Todesfälle, W nichtnegativ und
irreduzibel, R0 > 1, Start mit y(0) ≠ 0.

| Aussage | Urteil |
|---|---|
| **A:** beliebig viele Städte, δ_i ≥ γ_i, jeder Verlauf läuft ins endemische Gleichgewicht | **teilweise bekannt.** Methode und Art der Schwelle sind seit 2011 bis 2014 veröffentlicht. Ob der Satz selbst schon dasteht, ist **unklar** |
| **A':** dasselbe unter Bedingung S, die etwas unter δ_i = γ_i reicht (Pull Request 14) | nicht gefunden |
| **B:** zwei Städte, δ_i ≥ ¾ γ_i | nicht gefunden |

**Empfehlung:** A nicht als neu bezeichnen, bevor jemand Muroya und Kuniya 2014 gelesen hat. „Nicht gefunden“ heißt nicht „neu“.

Leseart: **[V]** im Volltext gelesen, **[A]** nur Abstract oder Suchauszug, **[E]** eigene Überlegung, ungeprüft. Kein Prüfurteil.

## 1. Was zu A schon veröffentlicht ist

**Muroya, Kuniya 2014 [A].** Appl. Math. Lett. 38, 73–78, doi 10.1016/j.aml.2014.07.005. Mehrgruppen-SIRS mit Ansteckung
zwischen den Gruppen. Laut Abstract liefert ein monotones Iterationsverfahren eine neue hinreichende Bedingung für globale
Stabilität bei **großen δ_k**. δ_k ist in der Vorgängerarbeit der Immunitätsverlust (`pruefungen/pr-003.md`, P5). Der genaue Satz war
in keiner frei erreichbaren Quelle zu finden.

**Übersicht SUT J. Math. 50 (2014), 205–245 [A].** Nakata, Enatsu, Inaba, Kuniya, Muroya, Takeuchi, doi 10.55937/sut/1424972727.
Nur Suchauszüge gesehen, sie zeigen:

- **Theorem 4.6:** Ist R0 > 1, η = 0 (keine Übersterblichkeit durch die Krankheit) und **δ > max{0, γ − 1}**, dann ist das endemische
  Gleichgewicht global asymptotisch stabil. Der Satz stammt laut Text aus [63, Corollary 1.1]. Vermutlich ist das Muroya, Enatsu,
  Nakata 2011, Nonlinear Anal. RWA 12, 1897–1910. Er steht im Abschnitt über Modelle mit **einer** Population.
- **Mehrere Gruppen:** „In [65], the monotone iterative method of [63] is extended to a multi-group SIRS model.“ [65] ist nach allem,
  was die Auszüge zeigen, Muroya und Kuniya 2014.

**Lesart [E]:** Die Zahl 1 ist wohl die auf 1 gesetzte Sterberate μ. Ohne diese Normierung hieße die Schwelle δ + μ > γ. Für μ = 0
wäre das genau **δ > γ**, also Aussage A ohne den Gleichheitsfall. Es liegt nahe, dass die Bedingung bei Muroya und Kuniya ähnlich
aussieht (etwa δ_k + μ_k > γ_k). **Das ist eine Vermutung, der Wortlaut fehlt.**

**Muroya, Kuniya, Enatsu 2015 [A].** DCDS-B 20, 3057–3091, doi 10.3934/dcdsb.2015.20.3057. Mehrgruppen-SIRS mit Verzögerung und
Rückfall. Laut Abstract ebenfalls eine Bedingung für kleine δ_k und, über monotone Iteration, eine für große δ_k.

### Gilt das ohne Geburten und Todesfälle?

In den Auszügen steht dazu nichts. Die Modelle dort enthalten beides. Der Kern des Verfahrens braucht es aber nicht [E]: Sei Y_i der obere
und u_i > 0 der untere Grenzwert von y_i auf Dauer, c_i = γ_i/δ_i < 1. Dann ist

```
γ_i Y_i ≤ (1 − Y_i − c_i u_i)(W Y)_i,      γ_i u_i ≥ (1 − u_i − c_i Y_i)(W u)_i
```

Nimmt man die Stadt mit dem größten Verhältnis r = Y_i/u_i, dann ist (W Y)_i ≤ r (W u)_i. Daraus folgt (1 − c_i)(Y_i − u_i) ≤ 0, also Y = u.
Das gilt für jede Zahl von Städten und jedes irreduzible W. Dass u_i > 0 ist (Persistenz), muss dazukommen. Mit Sterberate μ_i gilt dasselbe
mit c_i = γ_i/(μ_i + δ_i), was zur Schwelle der Übersicht passt. Für δ_i = γ_i liefert die Rechnung nur 0 ≤ 0.

**Folge:** Der Fall δ_i > γ_i ist mindestens eine naheliegende Anwendung einer bekannten Methode. Eigenständig sein könnten der
Gleichheitsfall, Bedingung S und der andere Beweisweg (größter Wert statt Iteration) samt Lean-Beweis.

## 2. Was zu B zu finden war

Kein Satz mit einer Schwelle unter γ, weder ¾ noch ein anderer Faktor, für zwei oder mehr Gruppen ohne Rang eins. Für **eine** Population
und für Rang eins mit gleichem γ ist globale Stabilität ohne Schwelle bekannt (`2026-12-22_literaturwache.md`). Die Bedingungen für
**kleine** δ_k bei Muroya u. a. sind ohne Sterberate nicht erfüllbar, soweit es (1.9) von 2013 betrifft. Für 2014 und 2015 ist das nicht geprüft.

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
von Muroya und Kuniya 2014 und die ersten 60 von Yang u. a. 2017, dazu die dort hinterlegten Zitatstellen. Keine gibt den Satz von 2014 wörtlich wieder.

**Nicht gelesen, weil die Netzfreigabe fehlt.** Laut Semantic Scholar sind alle drei Volltexte frei zugänglich:

| Arbeit | Seite |
|---|---|
| Muroya, Kuniya 2014, **entscheidend für A** | `www.sciencedirect.com` |
| Übersicht 2014 (SUT) | `projecteuclid.org` |
| Muroya, Kuniya, Enatsu 2015 | `www.aimsciences.org` |

Google Scholar, MathSciNet und zbMATH wurden nicht durchsucht.
