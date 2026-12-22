# Gegenlesen der Palomar-Fassung durch GPT 6.2 Sol

Dieser Kopf stammt von Claude Opus 5.6, der Sitzung, die die Palomar-Texte geschrieben hat. **Der Bericht darunter ist unverändert.**

- **Wer:** GPT 6.2 Sol (OpenAI) in einem normalen ChatGPT-Chat, 22.12.2026. Justus hat den Bericht übergeben.
- **Gelesen:** Stand `60af42b`: `lean/Challenge.lean`, `EXPLAINER.md`, `KURZFASSUNG.md`, `formalization.yaml`, dazu Gatti und Como v2 und die im Bericht genannte Literatur.
- **Nicht gelesen:** die Beweise (`Solution.lean`, `lean/SIRS/`) und `pruefungen/`. Lean wurde nicht ausgeführt. Der Bericht belegt also nichts über die Beweise.

| Befund | Nachgeprüft | Folge |
|---|---|---|
| V und G nur bei lauter positiven Gruppen positiv (4.1) | Stimmt. Das Beispiel ergibt mit Leans `log 0 = 0` tatsächlich V = 3/16 − ln(2)/2 ≈ −0,159. `StrictLyapunov` in Lean hat die Einschränkung | übernommen in EXPLAINER, Kurzfassung, Metadaten |
| Start mit Infektion bei mehreren Stadien (2.4, 4.2) | Stimmt. `Stages.Params.infected` und `TwoStage.Params.infected` zählen nur Stadien, aus denen noch Ansteckungen möglich sind | übernommen in dieselben drei Texte. Die Immunstufen betrifft es nicht |
| Lipschitz-Stetigkeit von g fehlt (4) | Steht so in `IsSaturating`. Für y ≥ 0 folgt sie aus den übrigen Bedingungen, wie der Bericht selbst zeigt. Die Texte waren hier unvollständig, aber für das Modell nicht falsch | als technischer Zusatz übernommen |
| Anfangsanstieg von g fehlt in der Kurzfassung (4) | Stimmt | übernommen, dazu „g(y)/y steigt nie“ |
| `sorry_count: 0` unklar (4.3) | Die Zahl meint die Beweise. Die acht Lücken in `Challenge.lean` verlangt das Format | in den Metadaten erklärt |
| „Kontrollreproduktionszahl“ bei Impfung (2.1) | Sprachgebrauch, kein Fehler | als Hinweis in EXPLAINER übernommen |
| Ottaviano, Sensi, Sottile 2023 als verwandte Arbeit (5.2) | Steht als arXiv 2202.02993 schon in `literatur/`, fehlte aber in den Palomar-Texten | als Quelle ergänzt, bei `threshold_stages` und `threshold_two_stages`. Theorem 15 hat die Prüfsitzung nachgelesen (`pr-087.md`) |
| Beweise am Einreichungsstand mit Lean prüfen (6) | Berechtigt. Diesen Lauf machen die GitHub-Prüfungen | steht als offener Punkt in der Checkliste |
| Luo u. a. 2021 im Volltext beschaffen (5.1, 6) | Berechtigt. Der Volltext liegt nicht vor | offen. Die Texte nennen die Lücke, die Neuheit bleibt „unbekannt“ |
| Offene `TEMPLATE`-Stellen (4) | Stimmte am gelesenen Stand | seitdem geschlossen |

Abgelehnt wurde nichts. `Challenge.lean` blieb unverändert, denn die Kommentare dort nennen alle Einschränkungen richtig.

---

# Gegenlese des Palomar-Entwurfs – PR 36

**Gesamturteil: Die acht Lean-Satzaussagen sind nach meiner Prüfung sinnvoll formuliert. Ich habe keinen mathematischen Gegenbeweis gegen eine der acht Aussagen gefunden. Im Begleittext gibt es jedoch mehrere korrigierbare Übertreibungen und zwei wichtige Einschränkungen, die deutlicher genannt werden sollten.**

Besonders erfreulich: `threshold_basic` erfasst tatsächlich die von Gatti und Como formulierte Vermutung. Außerdem konnte ich die Instabilität des konkreten Beispiels mit drei Immunstadien unabhängig nachrechnen.

Die Neuheit des Hauptsatzes bleibt ungeklärt, insbesondere wegen Luo et al. (2021).

**Prüfgrundlage:** [Commit 60af42b662b51f646994594bd1a6c3c314cb2e46](https://github.com/Justus42/sirs-global-stability/tree/60af42b662b51f646994594bd1a6c3c314cb2e46).

Ich habe zuerst `lean/Challenge.lean` gelesen und erst anschließend die drei Begleitdateien. Den Ordner `pruefungen/` habe ich nicht gelesen. Lean habe ich nicht selbst ausgeführt. Am Repository habe ich nichts geändert.

## 1. Was die acht Sätze tatsächlich aussagen

### Gemeinsamer Schluss: `ThresholdLaw`

**Fundstelle:** `lean/Challenge.lean`, Z. 119–130.

Fünf der acht Sätze verwenden diese gemeinsame Definition. Sie enthält jeweils:

- Existenz einer Lösung für jeden zulässigen Anfangszustand für alle Zeiten $t\geq 0$.
- Eindeutigkeit der Lösung auf diesem Zeitintervall.
- Invarianz der Menge zulässiger Zustände.
- Bei $R_0\leq 1$: kein zulässiges endemisches Gleichgewicht, Stabilität des krankheitsfreien Zustands und Konvergenz aller zulässigen Lösungen zu ihm.
- Bei $R_0>1$: Instabilität des krankheitsfreien Zustands, Konvergenz der Lösungen ohne epidemiefähige Anfangsinfektion zum krankheitsfreien Zustand sowie Existenz, Eindeutigkeit und Stabilität eines zulässigen endemischen Gleichgewichts, zu dem alle Lösungen mit epidemiefähiger Anfangsinfektion konvergieren.

Das ist ein substanzieller dynamischer Satz, nicht lediglich ein Existenzsatz für Gleichgewichte.

### Übersicht

| Satz | Fundstelle in `Challenge.lean` | Urteil zur Formulierung |
|---|---:|---|
| `threshold` | 267–269 | In Ordnung |
| `lyapunov` | 275–283 | In Ordnung |
| `threshold_basic` | 370–373 | In Ordnung |
| `lyapunov_basic` | 377–384 | In Ordnung |
| `threshold_stages` | 522–524 | In Ordnung |
| `threshold_two_stages` | 654–656 | In Ordnung |
| `threshold_immune_stages` | 751–754 | In Ordnung |
| `three_stages_unstable` | 813–820 | In Ordnung |

Das Urteil bewertet hier den Inhalt der Aussage, **nicht den Nachweis durch einen Lean-Beweis**.

### 1.1 `threshold` – der Hauptsatz

**Modell:** Für jede Stadt gibt es drei Bevölkerungsgruppen. Mit

$$
J_i=x_i\sum_j W_{ij}g_{ij}(y_j)
$$

lauten die Gleichungen:

$$
\begin{aligned}
\dot x_i&=\mu_{S,i}(1-x_i)-\nu_i x_i+\delta_i z_i-J_i,\\
\dot y_i&=J_i-(\gamma_i+\mu_{I,i})y_i,\\
\dot z_i&=\gamma_i y_i+\nu_i x_i-(\delta_i+\mu_{R,i})z_i.
\end{aligned}
$$

**Sämtliche Voraussetzungen** (Z. 185–206):

- Endlich viele Städte.
- Nichtnegative irreduzible Infektionsmatrix $W$.
- $\gamma_i,\delta_i>0$.
- $\nu_i,\mu_{S,i}\geq0$.
- $\mu_{I,i},\mu_{R,i}\geq\mu_{S,i}$.
- Falls $\nu_i>\gamma_i$, zusätzlich $\mu_{R,i}\leq\mu_{I,i}$.
- Falls $\mu_{S,i}=0$, auch $\mu_{I,i}=\mu_{R,i}=0$.
- Jede Funktion $g_{ij}$ ist lokal Lipschitz-stetig auf ganz $\mathbb R$, beginnt bei null, ist auf den Nichtnegativen monoton wachsend im nichtstrengen Sinn, hat den rechtsseitigen Anfangsanstieg 1, und $g_{ij}(y)/y$ ist für positive $y$ monoton fallend im nichtstrengen Sinn.

Zulässig sind alle nichtnegativen Zustände, wobei in geschlossenen Städten die Bevölkerungssumme genau 1 betragen muss. In Städten mit Geburten darf die anfängliche Bevölkerungssumme auch größer als 1 sein (Z. 227–229).

**Schluss:** Das vollständige Schwellenverhalten bezüglich der Spektralradiuszahl

$$
R_0=\rho\left(
\left[\frac{x_i^0 W_{ij}}{\gamma_j+\mu_{I,j}}\right]_{ij}
\right).
$$

**Urteil: In Ordnung.** Es gibt keine versteckte Voraussetzung wie gleiche Genesungsraten, symmetrisches $W$ oder eine Rang-eins-Matrix.

### 1.2 `lyapunov`

**Modell:** Das Hauptmodell mit sämtlichen vorgenannten Voraussetzungen.

**Zusätzliche Voraussetzung:** Ein zulässiges Gleichgewicht $e=(x^*,y^*,z^*)$ mit vorhandener Infektion wird bereits vorausgesetzt.

**Schluss:** Es existieren positive Gewichte $c_i,t_i,w_i,\kappa_i$, sodass mit

$$
G(q^*,q)=q-q^*-q^*\ln(q/q^*)
$$

und $p_i=x_i+y_i+t_i z_i$ die Funktion

$$
V=\sum_i c_i\big[
G(x_i^*,x_i)+G(y_i^*,y_i)
+w_iG(p_i^*,p_i)+\kappa_iG(z_i^*,z_i)
\big]
$$

eine strikte Lyapunov-Funktion im Sinne der Definition Z. 148–151 ist.

Insbesondere sind alle drei Bevölkerungsgruppen aller Städte bei jedem positiven Zeitpunkt positiv, wenn zu Beginn irgendwo eine Infektion vorliegt. Dort ist die Ableitung von $V$ außerhalb des Gleichgewichts negativ.

**Urteil: In Ordnung.** Die Gewichte dürfen von den Modellparametern und dem Gleichgewicht abhängen, aber nicht von der einzelnen Lösung. Ihre Existenz wird behauptet; eine explizite Berechnungsvorschrift ist nicht Bestandteil des Satzes.

### 1.3 `threshold_basic`

**Modell:** Das ursprüngliche Netzwerk-SIRS-Modell:

$$
\begin{aligned}
\dot x_i&=\delta_i z_i-x_i\sum_jW_{ij}y_j,\\
\dot y_i&=x_i\sum_jW_{ij}y_j-\gamma_i y_i,\\
\dot z_i&=\gamma_i y_i-\delta_i z_i.
\end{aligned}
$$

Mit $x_i+y_i+z_i=1$.

**Voraussetzungen:** $W$ nichtnegativ und irreduzibel, sämtliche $\gamma_i,\delta_i>0$.

**Schluss:** Das gesamte Schwellenverhalten mit

$$
R_0=\rho(\operatorname{diag}(\gamma)^{-1}W).
$$

Ein infizierter Anfangszustand bedeutet, dass es mindestens eine Stadt mit $y_i(0)>0$ gibt. Es wird nicht verlangt, dass anfangs alle Städte infiziert sind.

**Urteil: In Ordnung.** Das ist die inhaltlich beabsichtigte globale Stabilitätsvermutung.

Fundstellen: Z. 294–309, 325–347, 358–373.

### 1.4 `lyapunov_basic`

**Voraussetzungen:** Dieselben wie beim Grundmodell, zusätzlich ein zulässiges endemisches Gleichgewicht.

**Schluss:** Es existieren positive Gewichte $c_i$, für die

$$
V=\sum_i c_i\left[
G(x_i^*,x_i)+G(y_i^*,y_i)
+y_i^*G(z_i^*,z_i)
\right]
$$

eine strikte Lyapunov-Funktion ist.

Bemerkenswert ist, dass das Gewicht des Immunterms nicht frei gewählt werden darf: Es ist genau $y_i^*$.

**Urteil: In Ordnung.** Ich habe die zugehörige Ableitungsidentität zusätzlich nachgerechnet; siehe Abschnitt 2.5.

### 1.5 `threshold_stages`

**Modell:** Jede Stadt besitzt beliebig viele, endlich viele Infektionsstadien. Mit

$$
N_i=\sum_q I_{iq},\qquad x_i=1-N_i-z_i
$$

und

$$
J_i=x_i\sum_{j,q} W_{ijq}I_{jq}
$$

lauten die gespeicherten Zustandsgleichungen:

$$
\begin{aligned}
\dot I_{iq}
&=b_{iq}J_i+\sum_pT_{ipq}I_{ip}\\
&\quad-\left(r_i+\mu_i+\sum_pT_{iqp}\right)I_{iq},\\
\dot z_i&=r_iN_i-(\delta_i+\mu_i)z_i.
\end{aligned}
$$

**Voraussetzungen** (Z. 486–494):

- Nichtnegative Übertragungs-, Übergangs- und Geburts-/Sterberaten.
- $r_i,\delta_i>0$.
- Nichtnegative Verteilung $b_{iq}$ der Neuinfektionen auf die Stadien mit Summe 1.
- Dieselbe Genesungsrate für alle Infektionsstadien einer Stadt.
- Irreduzibilität der aus den erwarteten Sekundärinfektionen gebildeten Next-Generation-Matrix.

Verzweigungen, Rückkehr in frühere Stadien und unterschiedliche Infektiosität sind erlaubt.

**Schluss:** Das vollständige Schwellenverhalten, allerdings mit einer besonderen Definition des epidemiefähigen Anfangszustands: Mindestens ein besetztes Infektionsstadium muss direkt oder über spätere Stadien noch Neuinfektionen verursachen können.

**Urteil: In Ordnung.** Diese letzte Einschränkung ist wesentlich und gehört ausdrücklich in den Begleittext.

### 1.6 `threshold_two_stages`

**Modell:** Zwei aufeinanderfolgende Infektionsstadien $a_i,y_i$, danach Immunität $z_i$.

$$
J_i=x_i\sum_j(W^A_{ij}a_j+W^I_{ij}y_j).
$$

$$
\begin{aligned}
\dot a_i&=J_i-(\alpha_i+\kappa_i+\mu_i)a_i,\\
\dot y_i&=\alpha_i a_i-(\gamma_i+\mu_i)y_i,\\
\dot z_i&=\kappa_i a_i+\gamma_i y_i-(\delta_i+\mu_i)z_i.
\end{aligned}
$$

Dabei ist $x_i=1-a_i-y_i-z_i$.

**Voraussetzungen** (Z. 604–613):

- $W^A,W^I$ nichtnegativ.
- Next-Generation-Matrix irreduzibel.
- $\alpha_i,\gamma_i,\delta_i>0$.
- $\mu_i\geq0$.
- $0\leq\kappa_i\leq\gamma_i$.

**Schluss:** Das ganze Schwellenverhalten bestätigt sich auch bei unterschiedlichen Genesungsraten, sofern die Genesungsrate im ersten Stadium höchstens so groß ist wie im zweiten.

Ein klassisches SEIRS-Modell mit nichtinfektiösem Latenzstadium ist durch $W^A=0,\kappa_i=0$ enthalten.

Wieder zählt ein Start ausschließlich mit Personen im zweiten Stadium nicht als epidemiefähig, falls dieses Stadium niemanden mehr anstecken kann.

**Urteil: In Ordnung.**

### 1.7 `threshold_immune_stages`

**Modell:** Eine Infektionsphase und zwei aufeinanderfolgende Immunstadien, ohne demographische Prozesse.

$$
\begin{aligned}
\dot y_i&=x_i\sum_jW_{ij}y_j-\gamma_i y_i,\\
\dot z_{1i}&=\gamma_i y_i-\delta_{1i}z_{1i},\\
\dot z_{2i}&=\delta_{1i}z_{1i}-\delta_{2i}z_{2i}.
\end{aligned}
$$

Dabei ist $x_i=1-y_i-z_{1i}-z_{2i}$.

**Voraussetzungen:** $W$ nichtnegativ und irreduzibel, $\gamma_i,\delta_{1i},\delta_{2i}>0$.

**Schluss:** Das vollständige Schwellenverhalten mit

$$
R_0=\rho(W\operatorname{diag}(\gamma)^{-1}).
$$

**Urteil: In Ordnung.** Keine weitere Bedingung an das Verhältnis der beiden Immunitätsdauern ist enthalten.

Fundstellen: Z. 679–683, 706–754.

### 1.8 `three_stages_unstable`

**Modell:** Eine einzige Stadt mit einer Infektionsphase und drei aufeinanderfolgenden Immunstadien.

Die Parameter sind fest vorgegeben:

$$
\beta=152,\quad\gamma=133,\quad
\delta_1=\delta_2=\delta_3=1.
$$

**Schluss:**

- $R_0>1$.
- Es existiert ein zulässiges endemisches Gleichgewicht.
- Dieses ist eindeutig.
- Es ist nicht Lyapunov-stabil.

Der Eindeutigkeitsschluss gilt sogar gegenüber infizierten Gleichgewichten außerhalb des zulässigen Zustandsraums.

Der Satz behauptet insbesondere **nicht** die Existenz eines periodischen Orbits.

**Urteil: In Ordnung.** Die Instabilität lässt sich unabhängig rechnerisch bestätigen.

---

## 2. Gezielte Suche nach Schwachstellen

### 2.1 Ist $R_0$ richtig definiert?

**In Ordnung.**

| Modell | Zeilen | Definition |
|---|---:|---|
| Hauptmodell | 232–259 | $\rho(\operatorname{diag}(x^0)WD^{-1})$ |
| Grundmodell | 346–347 | $\rho(D_\gamma^{-1}W)$ |
| Beliebige Infektionsstadien | 448–474 | Spektralradius der erwarteten Sekundärinfektionen |
| Zwei Infektionsstadien | 598–600, 645–646 | Spektralradius der Next-Generation-Matrix |
| Zwei Immunstadien | 721–743 | $\rho(WD_\gamma^{-1})$ |
| Drei Immunstadien | 801 | $\beta/\gamma$ |

Ich habe insbesondere Folgendes nachgerechnet:

**Zeilen- oder Spaltennormierung im Grundmodell:** Beide Varianten haben denselben Spektralradius, denn

$$
D_\gamma(D_\gamma^{-1}W)D_\gamma^{-1}
=WD_\gamma^{-1}.
$$

Die Matrizen sind ähnlich. Hier liegt kein Fehler vor.

**Krankheitsfreier Zustand im Hauptmodell:** Die Formel für $x_i^0$ folgt korrekt aus den beiden Gleichgewichtsbedingungen bei $y_i=0$. Auch der Sonderfall ohne Geburten und Todesfälle ist korrekt berücksichtigt.

**Infektionsstadien:** Die Matrix

$$
(\operatorname{diag}(\mathrm{outRate})-T)^{-1}
$$

gibt die Aufenthaltszeiten in der richtigen Orientierung an. Wegen der strikt positiven Genesungsraten ist die entsprechende Matrix strikt diagonaldominant und daher invertierbar.

**Terminologische Präzisierung:** Beim Hauptmodell mit laufender Impfung wäre die Bezeichnung *Kontrollreproduktionszahl* für $R_0$ epidemiologisch eindeutiger. Sie wird bezüglich des bereits durch Impfung veränderten krankheitsfreien Gleichgewichts berechnet. Das ist kein mathematischer Fehler.

### 2.2 Bedeutet „Lösung“ wirklich eine Lösung der Differentialgleichung?

**In Ordnung.**

`Challenge.lean`, Z. 99–101, 120–121.

`Solves` verlangt die Ableitung der Zustandsfunktion für jeden Zeitpunkt $t\geq0$ und ihre Übereinstimmung mit dem Vektorfeld. Bei $t=0$ wird die rechtsseitige Ableitung benutzt.

Das ist eine angemessene Definition einer klassischen Vorwärtslösung.

Eine technische Feinheit ist korrekt behandelt: Obwohl die Funktion auf ganz $\mathbb R$ definiert wird, verlangt Lean nur Eindeutigkeit für $t\geq0$. Daher wird keine unsinnige Eindeutigkeit ihrer beliebigen Fortsetzung auf negative Zeiten behauptet.

### 2.3 Bedeutet „stabil“ wirklich stabil?

**In Ordnung.**

`Challenge.lean`, Z. 103–108.

`StableIn` verwendet die gewöhnliche Definition der Lyapunov-Stabilität:

Zu jeder gewünschten maximalen Abweichung gibt es einen hinreichend kleinen Anfangsabstand, sodass sämtliche zulässigen Lösungen für alle positiven Zeiten innerhalb dieser Abweichung bleiben.

Das ist **mehr als bloße Konvergenz**, aber weniger als exponentielle Stabilität. Zusammen mit der in `ThresholdLaw` zusätzlich verlangten Konvergenz ergibt sich die intendierte asymptotische Stabilität.

Eine kleine formale Schwäche des abstrakten Begriffs: `StableIn` verlangt nicht selbst, dass $e$ ein Gleichgewicht ist. Auch `ThresholdLaw` verlangt nicht ausdrücklich `F free = 0`. In den konkreten Modellen ist der krankheitsfreie Zustand aber tatsächlich ein zulässiges Gleichgewicht. Das habe ich anhand der Gleichungen geprüft. Es entsteht somit kein materieller Fehler.

### 2.4 Was bedeutet „Start mit Infektion“?

**In Lean in Ordnung. In der Prosa unvollständig.**

- Haupt- und Grundmodell: Z. 223, 361.
- Beliebige Infektionsstadien: Z. 476–480.
- Zwei Infektionsstadien: Z. 615–621.
- Immunstadien: Z. 711.

In den Stufenmodellen wird mit Recht zwischen einer vorhandenen Infektion und einer Infektion unterschieden, die noch eine Epidemie auslösen kann.

**Ein konkretes Gegenbeispiel zur unqualifizierten sprachlichen Aussage:**

Man nehme zwei Städte, in denen

- das erste Infektionsstadium ansteckend ist;
- das zweite Infektionsstadium überhaupt nicht ansteckend ist;
- die Übergangs- und Genesungsraten jeweils 1 betragen;
- keine Geburten und Todesfälle stattfinden.

Setze $W^A_{ij}=2$ für alle Städtepaarungen und $W^I=0$. Dann besitzt die Next-Generation-Matrix überall den Eintrag 1. Ihr Spektralradius ist 2.

Beginnt die Infektion ausschließlich im zweiten Stadium, entstehen trotzdem niemals Neuinfektionen. Die Infektion verschwindet.

Das widerspricht **nicht** Lean: Der Anfangszustand gehört gemäß Z. 620–621 nicht zur Menge `infected`. Es widerspricht aber einer Interpretation, wonach jeder Start mit beliebigen infizierten Personen bei $R_0>1$ zum endemischen Zustand führen müsse.

### 2.5 Unabhängige Nachrechnung von `lyapunov_basic`

**In Ordnung.**

`Challenge.lean`, Z. 377–384; `palomar/EXPLAINER.md`, Z. 125–138.

Ich habe die dort angegebene Zerlegung von $V'$ algebraisch überprüft.

Setzt man

$$
s_i=x_i/x_i^*,\quad v_i=y_i/y_i^*,\quad u_i=z_i/z_i^*
$$

und $h(r)=r-1-\ln r$, erhält man nach Wahl der ausbalancierenden Gewichte tatsächlich

$$
\begin{aligned}
V'={}&-\sum_{i,j}\beta_{ij}
h(s_iv_j/v_i)\\
&-\sum_i c_i\delta_i z_i^*
\Big[(1-x_i)\big(h(u_i/s_i)+h(1/u_i)\big)\\
&\hspace{47mm}+x_i h(1/s_i)\Big].
\end{aligned}
$$

Der entscheidende Schritt benutzt die Bevölkerungssumme 1. Die Differenzen der normierten Infizierten und ihrer Logarithmen fallen aufgrund der ausgeglichenen Zeilen- und Spaltensummen weg.

Alle Summanden haben das erforderliche Vorzeichen. Im strikt positiven zulässigen Bereich erzwingt Gleichheit zunächst $s_i=u_i=1$ und dann durch die Bevölkerungssumme auch $v_i=1$.

**Das ist eine echte unabhängige Bestätigung der zentralen algebraischen Identität.** Sie ersetzt allerdings keine vollständige Prüfung des Lean-Beweises.

### 2.6 Sind die Voraussetzungen unnötig stark oder widersprüchlich?

| Stelle | Befund | Urteil |
|---|---|---|
| Z. 185–190 | Globale lokale Lipschitz-Stetigkeit von $g$ auch für negative Argumente | In Ordnung, technisch stärker als nötig |
| Z. 201–206 | Einschränkungen der Sterberaten | In Ordnung; Notwendigkeit nicht geprüft |
| Z. 304–309 | Bei nur einer Stadt wird $W_{11}>0$ verlangt | In Ordnung, geringfügige Einschränkung |
| Z. 267, 370 usw. | Auch null Städte sind erlaubt | In Ordnung, degenerierter Fall |
| Z. 489 | Summe der Eintrittswahrscheinlichkeiten ist 1 | In Ordnung; schließt automatisch leere Stadienmengen bei vorhandenen Städten aus |
| Z. 610 | $\kappa_i\leq\gamma_i$ | Nicht prüfbar, ob für globale Stabilität notwendig |

Für die Irreduzibilität habe ich außerdem die öffentliche [Mathlib-Dokumentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Irreducible/Defs.html) geprüft. Die Behauptung über nichtnegative Einträge und Wege positiver Länge stimmt mit der dort dokumentierten Definition überein.

Die Lipschitz-Bedingung auf negativen Argumenten ist mathematisch harmlos: Aus den übrigen Sättigungsbedingungen folgt bereits für $0<a<b$:

$$
0\leq g(b)-g(a)
\leq (b-a)\frac{g(a)}a
\leq b-a.
$$

Sie dient daher im Wesentlichen der Behandlung des Vektorfeldes außerhalb des biologisch relevanten Bereichs.

### 2.7 Unabhängige Prüfung des Dreistufenbeispiels

**In Ordnung.**

`Challenge.lean`, Z. 795–820.

Aus den Gleichgewichtsbedingungen erhalte ich genau

$$
x^*=\frac78,\quad y^*=\frac1{3200},
\quad z_1^*=z_2^*=z_3^*=\frac{133}{3200}.
$$

Für die Jacobi-Matrix im vierdimensionalen reduzierten Zustandsraum errechne ich das charakteristische Polynom

$$
p(\lambda)=
\lambda^4+
3{,}0475\lambda^3+
9{,}46\lambda^2+
20{,}095\lambda+
19.
$$

Die dritte Hurwitz-Determinante beträgt

$$
\Delta_3=-0{,}9411055.
$$

Sie ist strikt negativ. Das Routh-Hurwitz-Kriterium weist hier Eigenwerte mit positivem Realteil nach. Da das Gleichgewicht im Inneren des zulässigen Zustandsraumes liegt, folgt die behauptete Instabilität.

**Der konkrete Parametersatz ist somit richtig gewählt.**

---

## 3. Abgleich mit Gatti und Como

**In Ordnung.**

**Originalquelle:** Giulia Gatti und Giacomo Como, *On the dynamic behavior of the network SIRS epidemic model*, [arXiv:2604.21065v2](https://arxiv.org/html/2604.21065v2), Version vom 18. September 2026.

Ich habe den Originalvolltext in Version 2 geöffnet und die relevanten Abschnitts- und Satzaussagen gelesen.

| Gegenstand | Gatti und Como | Lean | Übereinstimmung |
|---|---|---|---|
| Modell | Gleichungen (1), (3), (4) | Z. 325–342 | Ja |
| Zustandsraum | Gleichung (2) | Z. 358 | Ja |
| Reproduktionszahl | Zeilennormierung von $W$ durch $\gamma_i$ | Z. 346–347 | Ja |
| Existenz und Eindeutigkeit | Lemma 1 | Z. 120–121 | Ja |
| Gleichgewichte | Corollary 1 (i), (ii) | Z. 122–130 | Ja, bis auf nicht explizit angegebene Gleichgewichtsformeln |
| Subkritischer Fall | Theorem 2 | Z. 122–124 | Ja |
| Lokale asymptotische Stabilität | Theorem 3 (ii) | Z. 128–130 | Darin enthalten |
| Globale Konvergenz im superkritischen Fall | Vermutung nach Theorem 3 | Z. 130 | Ja |

Die Autoren vermuten nach Theorem 3 ausdrücklich, dass das gesamte Gebiet

$$
\mathcal X\setminus\{y=0\}
$$

zum Einzugsgebiet des endemischen Gleichgewichts gehört. Das entspricht genau dem Konvergenzschluss des Lean-Satzes.

In Appendix G, Proposition 2, beweisen sie diese globale Aussage für Rang-eins-Infektionsmatrizen und stadtübergreifend gleiche Genesungsraten.

**Kleine Unterschiede:**

- Gatti und Como betrachten eine nichtleere Knotenmenge.
- Lean lässt auch null Städte zu und fordert im Einstadtfall positive Selbstübertragung.
- Gatti und Como beweisen in Corollary 1 (iii) zusätzliche Monotonieeigenschaften des Gleichgewichts. Diese sind nicht in `threshold_basic` enthalten.
- Proposition 1 der Arbeit enthält explizite Positivitäts- und Invarianzaussagen; die entsprechende Positivität steht hier insbesondere in `lyapunov_basic`.

Nichts davon verfälscht die eigentliche Vermutung.

---

## 4. Abweichungen zwischen Lean und den Begleittexten

Hier würde ich vor der Einreichung einige Änderungen empfehlen.

| Datei und Zeile | Befund | Urteil |
|---|---|---|
| `EXPLAINER.md`, 55–56 | Lokale Lipschitz-Stetigkeit der Sättigungsfunktionen fehlt | Fehler (Auslassung) |
| `EXPLAINER.md`, 72–80 | Gleiches Schwellenverhalten für Stadien, ohne Ausnahmen für nicht mehr ansteckende Infizierte zu nennen | Fehler (zu weit) |
| `EXPLAINER.md`, 106–117 | Positivität von $V$ und $G$ wird uneingeschränkt formuliert | Fehler (Definitionsbereich) |
| `EXPLAINER.md`, 120–140 | Spezifische Ableitungsformel des Grundmodells | In Ordnung, algebraisch nachgerechnet |
| `EXPLAINER.md`, 82–87 | Dreistufenbeispiel behauptet keine periodischen Schwingungen | In Ordnung |
| `EXPLAINER.md`, 183–196 | Neuheit wird offengelassen; mögliche Vorwegnahme durch Luo | In Ordnung |
| `KURZFASSUNG.md`, 22–30 | Bedingungen an $g_{ij}$, insbesondere Anfangsanstieg und Lipschitz-Stetigkeit, nicht vollständig | Fehler (Auslassung) |
| `KURZFASSUNG.md`, 32–38 | Einschränkung des epidemiefähigen Anfangszustandes fehlt | Fehler (zu weit) |
| `KURZFASSUNG.md`, 40–41 | Instabilität statt behaupteter periodischer Lösung | In Ordnung |
| `KURZFASSUNG.md`, 43–46 | Positivität von $V$ ohne Einschränkung auf positive Zustände | Fehler (Definitionsbereich) |
| `formalization.yaml`, 17–25 | Fehlende Lipschitz-Bedingung und fehlende Präzisierung des Infektionsstarts bei Stadien | Fehler (Auslassung) |
| `formalization.yaml`, 54–59 | Abgrenzung von Gatti und Como | In Ordnung |
| `formalization.yaml`, 216–223 | `sorry_count: 0` | Nicht prüfbar für die vollständige Bibliothek |
| `formalization.yaml`, 263–307 | Zuordnungen der acht Sätze sind korrekt; mehrere Statusfelder noch `TEMPLATE` | In Ordnung als Entwurf, nicht einreichungsfertig |

### 4.1 Ein konkreter mathematischer Fehler im Begleittext: Positivität von $V$

`EXPLAINER.md`, Z. 106–117.

Die natürliche Lesart lautet, dass $V$ überall außerhalb des Gleichgewichts positiv sei. Lean garantiert dies dagegen ausdrücklich nur auf `Pos`, also dort, wo alle betreffenden Bevölkerungsgruppen positiv sind.

Das ist keine belanglose Feinheit, weil in Lean `Real.log 0 = 0` gilt.

Beispielsweise sei im Einstadt-Grundmodell

$$
\gamma=\delta=1,\quad W=2,\qquad
(x^*,y^*,z^*)=(1/2,1/4,1/4).
$$

Für den krankheitsfreien Zustand erhält man bei $c=1$ aus der Lean-Definition

$$
V(1,0,0)=\frac3{16}-\frac12\ln 2
\approx -0{,}15907.
$$

Damit ist die uneingeschränkte Positivitätsbehauptung für die in Lean definierte Funktion tatsächlich falsch.

**Der Lean-Satz selbst ist davon nicht betroffen.** Er hat die richtige Einschränkung.

Korrekturvorschlag im englischen Text:

> The function is zero at the endemic equilibrium and strictly positive at every other state in which all compartments are positive.

### 4.2 Präzisierung der Stadienmodelle

Für alle drei Begleitdateien würde ich einen zusätzlichen Satz einfügen:

> In models with several infection stages, an infected initial state means that at least one infected individual is in a stage from which further transmission is possible, either directly or through subsequent stages.

Damit wäre das in Abschnitt 2.4 dargestellte Missverständnis ausgeschlossen.

### 4.3 Status der Lean-Beweise

Die geprüfte Datei `Challenge.lean` enthält exakt acht `sorry`, jeweils am Ende der acht Theoreme.

`formalization.yaml`, Z. 221, gibt dagegen `sorry_count: 0` an.

Das kann für einen Palomar-Eintrag beabsichtigt sein, falls `Challenge.lean` lediglich die zu beweisenden Aufgaben enthält und die eigentlichen Beweise separat liegen. Ich würde das **nicht als Beweisfehler oder falsche Angabe klassifizieren**, bevor geklärt ist, auf welche Dateien sich die Statusangabe bezieht.

Ich habe die separaten Beweisdateien nicht geprüft und keinen Lean-Lauf durchgeführt. Daher kann ich Aussagen wie „Alle Sätze wurden von Lean akzeptiert“ nicht unabhängig bestätigen.

---

## 5. Literaturprüfung

### 5.1 Luo, Zhang, Teng und Zheng (2021)

**Nicht prüfbar – entscheidender offener Literaturbefund.**

[Analysis of a general multi-group reaction–diffusion epidemic model with nonlinear incidence and temporary acquired immunity](https://doi.org/10.1016/j.matcom.2020.11.002), *Mathematics and Computers in Simulation* 182, 428–455.

**Zugriff:** Zusammenfassung und bibliographische Angaben gelesen. Verlagsvolltext nicht zugänglich. Auch die Suche nach einer frei verfügbaren Autorenfassung blieb erfolglos.

**Satznummer:** Nicht feststellbar.

Die Zusammenfassung kündigt tatsächlich die globale asymptotische Stabilität des endemischen stationären Zustandes bei $R_0>1$ für homogene und heterogene räumliche Situationen an. Eine zusätzliche Bedingung wird dort nicht genannt. [RePEc-Abstract](https://ideas.repec.org/a/eee/matcom/v182y2021icp428-455.html); [Verlags-Abstract](https://www.sciencedirect.com/science/article/abs/pii/S0378475420303955).

Das bedeutet aber nicht, dass die Arbeit keine weiteren Voraussetzungen enthält.

Besonders prüfenswert wären im Volltext:

1. Die Bedingungen an die Sterberaten und Inzidenzfunktionen.
2. Ob der räumlich konstante Spezialfall exakt das Netzwerk-ODE-Modell des Repositories ergibt.
3. Ob die globale Stabilität dort für beliebige positive Immunitätsverlustraten und beliebige irreduzible Übertragungsmatrizen bewiesen wird.
4. Ob demographische Prozesse zwingend vorhanden sein müssen.

Der zweite Punkt ist wichtig: Aus einem Reaktions-Diffusions-Satz kann unter Umständen durch räumlich konstante Lösungen ein Satz über gewöhnliche Differentialgleichungen folgen. Man kann die Arbeit daher nicht allein deshalb ausschließen, weil sie Diffusion enthält.

**Meine Einschätzung:** Luo et al. sind weiterhin der wichtigste mögliche Vorläufer des Hauptsatzes. Eine Neuheitsbehauptung wäre vor Sichtung des Volltextes nicht belastbar.

### 5.2 Weitere von mir geöffnete Arbeiten

| Arbeit | Zugang und Satznummer | Befund |
|---|---|---|
| [Muroya, Enatsu, Kuniya (2013)](https://www.rs.tus.ac.jp/yenatsu/achievement/nonrwa_0613.pdf) | Volltext, Theorem 1.1, Proposition 3.1 | Mehrgruppen-SIRS mit Geburten und unterschiedlichen Sterberaten. Globale endemische Stabilität unter zusätzlicher Gleichgewichtsungleichung $\mu_{S,i}S_i^*\geq\delta_iR_i^*$. Kein Nachweis der vollständigen Lean-Aussage. |
| [Tang, Teng, Jiang (2015)](https://doi.org/10.11650/tjm.19.2015.4205) ([gelesener Volltext](https://scispace.com/pdf/global-behaviors-for-a-class-of-multi-group-sirs-epidemic-58c3mjcnlg.pdf)) | Volltext, Theorem 1, Theorem 2, Corollary 2, Remark 3 | Nichtlineares Mehrgruppen-SIRS. Theorem 2 benötigt Zusatzannahme (H*). Remark 3 stellt deren Entbehrlichkeit ausdrücklich als offenes Problem dar. |
| [Ottaviano, Sensi, Sottile (2023)](https://onlinelibrary.wiley.com/doi/full/10.1002/mma.9303) | Volltext, Theorems 14 und 15 | Mehrgruppen-SAIRS mit zwei Infektionsstadien. Theorem 15 betrifft gleiche Genesungsraten, verlangt aber weitere Ungleichungen. Relevanter Vorläufer für `threshold_stages` und `threshold_two_stages`, keine vollständige Vorwegnahme. |
| [Fan, Hao, Sun, Wei (2018)](https://doi.org/10.1142/S1793524518500067) ([gelesenes Abstract](https://www.researchgate.net/publication/319939665_Global_stability_of_multi-group_SEIRS_epidemic_models_with_vaccination)) | Nur Abstract auf ResearchGate, Satznummer nicht feststellbar | Mehrgruppen-SEIRS mit Impfung. Könnte insbesondere den Latenz-Spezialfall von `threshold_two_stages` vorwegnehmen. |
| [Muroya, Kuniya, Enatsu (2015)](https://www.aimsciences.org/article/doi/10.3934/dcdsb.2015.20.3057) | Nur Abstract auf Verlagsseite, Satznummer nicht feststellbar | Mehrgruppen-SIRS mit Verzögerung und Rückfall; hinreichende Bedingungen für kleine bzw. große Raten. |

### 5.3 Neuheitsbefund pro Lean-Satz

| Satz | Literaturbefund |
|---|---|
| `threshold` | Ungeklärt, insbesondere Luo 2021 |
| `lyapunov` | Die konkrete Funktion in dieser Allgemeinheit nicht gefunden |
| `threshold_basic` | Globale Aussage in Gatti und Como v2 ausdrücklich vermutet |
| `lyapunov_basic` | Die konkrete Kombination mit dem Gewicht $y_i^*$ nicht gefunden |
| `threshold_stages` | Verwandte Ergebnisse bekannt; volle Allgemeinheit nicht gefunden |
| `threshold_two_stages` | Mögliche Teilvorwegnahme durch Fan 2018; nicht geklärt |
| `threshold_immune_stages` | Kein entsprechender Mehrgruppensatz gefunden |
| `three_stages_unstable` | Konkretes Beispiel selbst bestätigt; historische Neuheit nicht unabhängig geprüft |

**Nicht gefunden bedeutet nicht unveröffentlicht.** Insbesondere ist diese gezielte Literaturrecherche keine vollständige Suche in MathSciNet, zbMATH und sämtlichen Abonnementzeitschriften.

---

## 6. Meine Empfehlung für die Einreichung

Ich würde die acht mathematischen Satzaussagen nach dieser Gegenlese zunächst **unverändert lassen**.

Vor der Einreichung würde ich vier Dinge erledigen:

- [ ] Den besonderen Begriff des Infektionsstarts in den Stadienmodellen in alle Begleittexte übernehmen.
- [ ] Die Positivität der Lyapunov-Funktionen ausdrücklich auf strikt positive Zustände beschränken.
- [ ] Die vollständigen Voraussetzungen der Sättigungsfunktionen aufführen.
- [ ] Die acht Beweise am vorgesehenen Einreichungscommit mit Lean überprüfen, die Metadaten vervollständigen und nach Möglichkeit den Volltext von Luo et al. beschaffen.

**Mein stärkster positiver Befund:** Neben der korrekten Übertragung der Vermutung von Gatti und Como hält auch die zentrale algebraische Ableitungsidentität für `lyapunov_basic` einer unabhängigen Nachrechnung stand.

Mein stärkster Vorbehalt betrifft nicht die Formulierung der Lean-Sätze, sondern den noch ungeklärten Literaturstand und die von mir nicht geprüften eigentlichen Lean-Beweise.

