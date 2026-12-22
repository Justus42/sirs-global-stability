# Was ist schon bekannt? Zu den Pull Requests 89 (allgemeines f) und 90 (Todesfälle, Ansteckung nach Anteil)

Stand 22.12.2026, Claude Opus 5.6. Kein Prüfurteil über die beiden Beweise. „Nicht gefunden“ heißt nicht „neu“.

Lesestand: [V] Volltext, [T] Teile, [A] nur Abstract oder Suchauszug, [Z] nur aus zweiter Hand (zbMATH-Referat oder zitierende Arbeit), [E] eigene, ungeprüfte Überlegung.
**Überholt in zwei Punkten:** Die Volltexte von Li, Wang, Zhao 2026 und Tang, Teng, Abdurahman 2017 liegen inzwischen vor. Es gilt `2026-12-22_volltexte-li-tang.md`, vor allem statt der Abschnitte 2.3 und 3.3 hier.

Verglichen mit PR 89 am Stand `9b4b3d0` und PR 90 am Stand `b986dcb`. Beide Sätze sind dort als „behauptet“ geführt.

## 1. Antwort

| Behauptung | Bekannt? | Worauf das beruht |
|---|---|---|
| **PR 89, Netz:** (H\*) entbehrlich bei gleichen Sterberaten | **Nichts gefunden.** Keine der 4 gelisteten zitierenden Arbeiten beseitigt (H\*) | Zitatliste [A]. Luo u. a. 2021 bleibt ungelesen |
| **PR 89, eine Stadt**, allgemeines f(S)g(I) | **Unklar.** Es gibt eine einschlägige Arbeit derselben Gruppe (Tang, Teng, Abdurahman 2017), nach einem Hinweis aus zweiter Hand nur unter Bedingungen | [Z] |
| **PR 90, eine Stadt**, feste Zuwanderung Λ | **Sehr wahrscheinlich seit 2004 bekannt** (Chen Junjie) | [A] und eine zitierende Arbeit [Z] |
| **PR 90, Netz**, feste Zuwanderung Λ | **Nichts gefunden.** Die Arbeit von 2026 beweist ihn laut Auszug nicht | [A] |
| **PR 90, Abschnitt 6, eine Stadt**, Geburten b·N | **Bekannt, ohne Zusatzbedingung** (Busenberg, van den Driessche 1990; Razvan 2001) | Razvan [V], Busenberg [Z] |
| **PR 90, Abschnitt 6, Netz**, Geburten b·N | Nichts gefunden | Suche |

**Zur Rückfrage nach der Arbeit von 2026:** „Offen“ gilt dort nicht nachweislich für genau das Modell aus PR 90. Einzelheiten in Abschnitt 3.3.

**Palomar-Fassung:** Kein Satz darin wird durch diese Suche falsch. Siehe Abschnitt 4.

## 2. PR 89: Remark 3 von Tang, Teng, Jiang 2015

### 2.1 Zitierende Arbeiten

Semantic Scholar listet vier. Gelesen sind nur Titel und Abstract, soweit vorhanden.

| Arbeit | Warum sie (H\*) nicht beseitigt |
|---|---|
| Luo, Tang, Teng, Zhang 2019, doi 10.1016/j.nonrwa.2019.05.008 | SIR mit Diffusion, kein Immunitätsverlust |
| Zeitlich fraktionales SIR mit mehreren Gruppen 2022, doi 10.15388/namc.2022.27.25192 | kein Immunitätsverlust |
| Stochastisches SIS 2019, doi 10.1016/j.physa.2019.121555 | keine immune Klasse |
| COVID-Modell mit Migration 2022, doi 10.1016/j.isatra.2022.12.006 | anderes Modell, andere Frage |

(H\*) betrifft nur das Glied δR. Ohne Immunitätsverlust stellt sich die Frage nicht. Die Zitatliste kann unvollständig sein.

### 2.2 Arbeiten, die nicht zitieren, aber einschlägig sein könnten

- **Luo, Zhang, Teng, Zheng 2021**, doi 10.1016/j.matcom.2020.11.002 [A]. Weiterhin der einzige ernsthafte Kandidat für ein Netz, siehe `2026-12-22_luo-2021.md`.
- **Muroya, Kuniya, Enatsu 2015**, doi 10.3934/dcdsb.2015.20.3057 [A]: hinreichende Bedingungen.
- Neuere Arbeiten zu SIRS mit mehreren Gruppen behandeln die Stabilität weiter als bedingt, zum Beispiel arXiv 2202.02993 und doi 10.1007/s00285-024-02073-0. Das spricht dagegen, dass die Frage allgemein erledigt ist, beweist es aber nicht.

### 2.3 Eine Stadt

- **Tang, Teng, Abdurahman 2017**, „A New Lyapunov Function for SIRS Epidemic Models“, doi 10.1007/s40840-016-0315-5 [Z]. Laut zbMATH-Referat: S' = A − βf(S)g(I) − d₁S − ηS + δR, dazu I und R mit eigenen Sterberaten und Impfung.
  Das enthält das Modell von PR 89 für eine Stadt. Das Referat sagt nicht, ob der endemische Fall ohne Zusatzbedingung gilt.
  Hinweis auf Bedingungen: Cervantes-Pérez und Ávila-Vales (arXiv 1707.06601 [V], S. 7) wandeln die Lyapunov-Funktion dieser Arbeit ab und nennen ihre beiden Annahmen (A1) und (A2) ähnlich zu den dort benutzten.
  Beide sind echte Einschränkungen, (A1) ist eine Ungleichung zwischen den Raten.
- **Cervantes-Pérez, Ávila-Vales 2017**, arXiv 1707.06601 [V]: eine Stadt, f(S, I) allgemein, Tod durch die Krankheit. Endemischer Fall nur unter (A1) und (A2) (Theorem 4.2).
  **Vorsicht [E]:** Ihre Voraussetzung (H1) verlangt f(S, I) = I·f₁(S, I) mit f glatt für alle S, I ≥ 0. Ansteckung nach Anteil passt formal nicht hinein, weil dort N auch R enthält.
- **Lahrouz u. a. 2012**, doi 10.1016/j.amc.2011.12.024 [A]: laut arXiv 1707.06601 ist die Ansteckung dort βSI/ψ(I), also linear in S. Allgemeines f(S) ist damit nicht abgedeckt [Z].

## 3. PR 90: Todesfälle durch die Krankheit, Ansteckung nach Anteil

Zwei Modelle auseinanderhalten:

- **C (Hauptsatz von PR 90):** feste Zuwanderung Λ. Die Bevölkerung N ändert sich und geht in die Ansteckung ein.
- **B (Abschnitt 6 von PR 90):** Geburten b·N. In Anteilen gerechnet fällt N heraus, für eine Stadt bleiben zwei Gleichungen.

### 3.1 Eine Stadt, Modell C

- **Chen Junjie 2004**, „An SIRS epidemic model“, Appl. Math. J. Chinese Univ. Ser. B 19, 101–108, doi 10.1007/s11766-004-0027-8 [A].
  Laut Abstract: feste Zuwanderung, allgemeine Kontaktrate, dazu direkter Übergang von infiziert zu empfänglich. Oberhalb der Schwelle ist das endemische Gleichgewicht lokal stabil,
  für das Massenwirkungsgesetz **und für die Ansteckung nach Anteil auch global**. Eine zitierende Arbeit (doi 10.1016/j.aml.2017.03.005 [Z]) beschreibt das Modell als SIRS mit Standardinzidenz und **Tod durch die Krankheit**.
  Damit ist der Satz von PR 90 für eine Stadt sehr wahrscheinlich enthalten. Offen bleibt, ob Chen Bedingungen an die Raten stellt, die der Abstract nicht nennt.
- **Vargas-De-León 2011**, doi 10.1016/j.chaos.2011.09.002 [A]: dasselbe Modell, SIRS nur unter einer Bedingung an die Parameter, als teilweise Antwort auf ein offenes Problem bezeichnet.
  Das passt schlecht zu Chen 2004. Entweder kannte die Arbeit Chen nicht, oder Chens Satz ist enger als der Abstract klingt. **Nur der Volltext von Chen klärt das.**
- **Mena-Lorca, Hethcote 1992**, doi 10.1007/BF00173264, ungelesen. Laut Tang, Teng, Abdurahman 2017 [Z] behandelt die Arbeit lokale und globale Stabilität für das Massenwirkungsgesetz und für die Ansteckung nach Anteil. Vermutlich stammt das offene Problem von dort.
- **Thieme, van den Driessche 1999**: nur Massenwirkungsgesetz, wie PR 90 richtig schreibt.

### 3.2 Eine Stadt, Modell B

- **Busenberg, van den Driessche 1990**, J. Math. Biol. 28, 257–270, doi 10.1007/BF00178776 [Z, zbMATH-Referat]: SIRS mit Geburten b·N, Tod durch die Krankheit (auch bei Immunen) und Ansteckung nach Anteil. Vollständige globale Analyse.
- **Razvan 2001**, arXiv math/0009223 [V, ausgelesener Text], Theorem 3.6: R0 ≤ 1 führt zur Krankheitsfreiheit, R0 > 1 in das eine endemische Gleichgewicht der Anteile, **ohne Zusatzbedingung**. Remark 1 dort nennt Busenberg und van den Driessche als Spezialfall.
- **Folge:** Die Bedingung d·i\* ≤ b + min(b, δ(1 − i\*)) aus PR 90, Abschnitt 6, ist für eine Stadt unnötig, und der dort als offen geführte Rest ist für eine Stadt seit 1990 erledigt.
- d'Onofrio, Manfredi, Salinelli 2018, arXiv 1812.10676 [V], beweisen für ein ähnliches Modell in Anteilen noch einmal nur einen bedingten Satz. Spätere bedingte Sätze zeigen also nicht, dass ein Problem offen ist. Das gilt auch für Vargas-De-León 2011.
- Der Beweis nutzt, dass das System in Anteilen eben ist. Er überträgt sich nicht unmittelbar auf Modell C oder auf Netze [E].

### 3.3 Netz: die Arbeit von 2026

Li, Wang, Zhao, „Analysis of a multigroup SIRS model with structured mixing and disease-induced mortality factor“, J. Appl. Math. Comput. 72 (2026), Art. 212, doi 10.1007/s12190-026-02864-2 [A, nur Suchauszüge].

**Heißt der Fall ohne Zusatzbedingung dort offen, und gilt das für genau das Modell aus PR 90?** Nach den Auszügen:

1. Das Modell hat mehrere Gruppen, Immunitätsverlust und Tod durch die Krankheit. Es ist nah an Modell C.
2. Die globale endemische Stabilität beweisen sie nur, wenn der Tod durch die Krankheit **weggelassen** wird, und auch dann nur unter einer Zusatzbedingung.
3. Offen nennen sie den Fall ohne diese Bedingung. Das bezieht sich nach Punkt 2 zunächst auf das Modell **ohne** Tod durch die Krankheit. Den Fall mit Todesfällen nennen sie gesondert als Grenze ihrer Arbeit.

Der Netzsatz aus PR 90 steht dort also laut Auszug **nicht**. Er wäre eine Antwort auf die genannte Grenze, falls die Mischung zwischen den Gruppen zu W_ij·y_j/N_j passt.
Ob sie passt und ob ihre Sterbe- und Zuwanderungsraten dieselben sind, ist am Original zu prüfen. Bis dahin sollte niemand schreiben, PR 90 löse eine dort gestellte offene Frage.

Damit ist auch die Kurzform in früheren Übersichten („der Fall ohne die Bedingung heißt dort offen“) zu knapp: Sie sagt nicht, dass es um das Modell ohne Todesfälle geht.

### 3.4 Netz: sonstige Funde

- Liu, Jiang, Hayat, Alsaedi 2019, doi 10.3934/dcds.2019249 [A], und Cao u. a. 2020, doi 10.1016/j.physa.2020.124628 [A]: stochastische SIRS-Modelle mit Ansteckung nach Anteil. Aussagen zu Aussterben und Fortbestand, keine globale Stabilität des endemischen Gleichgewichts.
- Kuniya, Muroya 2015, doi 10.1016/j.amc.2015.05.124 [A]: SIS, keine immune Klasse.

## 4. Folgen

- **PR 90** sollte Chen 2004, Busenberg und van den Driessche 1990 und Razvan 2001 nennen, den Satz für eine Stadt nicht als neu darstellen und in Abschnitt 6 die Bedingung für eine Stadt streichen. Ich habe dort nichts geändert.
- **PR 89** sollte für eine Stadt Tang, Teng, Abdurahman 2017 als ungelesene, einschlägige Arbeit nennen.
- **Palomar:** keine Korrektur nötig. Die Fassung sagt für eine Stadt mit Impfung und allgemeiner Ansteckungsfunktion schon „probably“ bekannt. Tang, Teng, Abdurahman 2017 wäre eine mögliche zusätzliche Quelle dafür, Lesestand Referat.

## 5. Fehlende Volltexte, nach Wichtigkeit

| | Arbeit | Link | Was davon abhängt |
|---|---|---|---|
| 1 | Li, Wang, Zhao 2026 | [PDF bei Springer](https://link.springer.com/content/pdf/10.1007/s12190-026-02864-2.pdf), laut Semantic Scholar frei lesbar | ob der Netzsatz aus PR 90 dort steht oder dort offen heißt |
| 2 | Chen 2004 | [Springer](https://doi.org/10.1007/s11766-004-0027-8), [ResearchGate](https://www.researchgate.net/publication/227071361_An_SIRS_epidemic_model) | ob PR 90 für eine Stadt bekannt ist |
| 3 | Tang, Teng, Abdurahman 2017 | [Springer](https://doi.org/10.1007/s40840-016-0315-5) | ob PR 89 für eine Stadt bekannt ist, dazu Impfung und drei Sterberaten für den Hauptsatz |
| 4 | Vargas-De-León 2011 | [ResearchGate](https://www.researchgate.net/publication/251627245_On_the_global_stability_of_SIS_SIR_and_SIRS_epidemic_models_with_standard_incidence) | genaue Bedingung und Herkunft des offenen Problems |
| 5 | Mena-Lorca, Hethcote 1992 | [Springer](https://doi.org/10.1007/BF00173264) | ursprüngliche Fragestellung |
| 6 | Busenberg, van den Driessche 1990 | [Springer](https://doi.org/10.1007/BF00178776) | nur zum Abgleich, Razvan deckt den Fall ab |

Luo u. a. 2021 bleibt wichtig für PR 89. Justus hat sie schon vergeblich gesucht, deshalb steht sie nicht in der Liste.

## 6. Suchweg und Lücken

- Semantic Scholar: Zitate von Tang, Teng, Jiang 2015, von Tang, Teng, Abdurahman 2017 (keine gelistet), von Mena-Lorca, Hethcote 1992 und teilweise von Vargas-De-León 2011 (180 gelistet, nur ein Teil durchgesehen). Einige Suchen scheiterten an der Abfragegrenze.
- zbMATH mit Referaten, alphaXiv, Websuche. Kein MathSciNet, kein Google Scholar, keine chinesischen Datenbanken. Gerade dort kann zu diesem Thema mehr stehen.
- Springer war von hier aus nicht lesbar (Umleitung auf einen gesperrten Anmeldeserver). Nichts wurde umgangen.
