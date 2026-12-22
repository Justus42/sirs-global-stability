# Tang, Teng, Jiang 2015: Was dort offen ist und was unsere Sätze davon beantworten

Stand 22.12.2026, Claude Opus 5.6. Kein Prüfurteil. Fremde Beweise wurden gelesen, nicht unabhängig geprüft.
Dieser Bericht ersetzt die Angaben zu dieser Arbeit in `2026-12-22_fremdberichte.md` (Pull Request 49), wo sie noch als ungelesen steht.

**Arbeit:** Q. Tang, Z. Teng, H. Jiang, „Global behaviors for a class of multi-group SIRS epidemic models with nonlinear incidence rate“, Taiwanese J. Math. 19 (2015), 1509–1532,
doi 10.11650/tjm.19.2015.4205. **[V]**, vollständig gelesen (PDF von Justus, nicht im Repo).

Leseart: **[V]** Volltext, **[T]** Teile, **[A]** nur Abstract oder Suchauszug, **[E]** eigene Überlegung, ungeprüft.

## 1. Antwort

- **Die Arbeit nimmt unseren Satz nicht vorweg.** Ihre endemische Stabilität braucht eine Zusatzbedingung und positive Sterberaten. Unser Grundmodell ohne Geburten ist nicht enthalten.
- **Sie nennt als offen, ob es ohne die Zusatzbedingung geht.** Unser Satz mit Geburten beantwortet das **nur in einem Sonderfall**: Ansteckung proportional zu S und I, gleiche Sterberate in allen drei
  Zuständen, feste Gruppengröße.
- **Pull Request 57 behauptet mehr**, mit Todesfällen durch die Krankheit und schwankender Gruppengröße. Stimmt der Handbeweis dort, ist der ganze Fall mit einfacher Ansteckung (f(S) = S, g(I) = I) beantwortet. Er ist
  noch nicht geprüft. Offen bleibt auch dann die nichtlineare Ansteckung.
- **Ihre offene Frage zu SEIRS ist eine andere als unsere.** Unser Satz mit Latenzzeit beantwortet sie nicht.
- **Neuer Hauptverdacht:** Luo, Zhang, Teng, Zheng 2021 [A] könnten die Frage beantwortet haben (Abschnitt 5). Ungelesen. **Neuheit bleibt unbekannt.**

## 2. Modell und Sätze

Modell (4), S. 1511, für Gruppen k = 1, …, n:

```
S_k' = b_k − Σ_j β_kj f_k(S_k) g_j(I_j) − μ_k1 S_k + δ_k R_k
I_k' = Σ_j β_kj f_k(S_k) g_j(I_j) − (μ_k2 + γ_k) I_k
R_k' = γ_k I_k − (μ_k3 + δ_k) R_k
```

b_k, μ_k1, μ_k2, μ_k3, γ_k > 0 und δ_k, β_kj ≥ 0 (S. 1512). μ_k2 darf Tod durch die Krankheit enthalten. Die Gruppengröße ist nicht fest.

| Voraussetzung | Wortlaut in Kurzform | Seite |
|---|---|---|
| (H) | f_k und g_k lokal Lipschitz und streng steigend, g_k(0) = 0, g_k'(0) > 0 existiert, **I/g_k(I)** streng steigend | 1512 |
| (6) | μ_k1 ≤ min(μ_k2, μ_k3) | 1512 |
| (7) | (β_kj) irreduzibel | 1512 |
| (H*) | Es gibt ω_k > 0, sodass für alle S ≠ S_k*: A ≤ 0 und μ_k1 + δ_k R_k* A ≥ 0, mit A = 1/(S − S_k*) − ω_k f_k(S)/(f_k(S) − f_k(S_k*)) | 1529 |

- **Theorem 1** (S. 1515): Unter (H), (6), (7) stirbt die Infektion bei R0 ≤ 1 aus. Bei R0 > 1 bleibt sie dauerhaft.
- **Theorem 2** (S. 1529): Unter (H), **(H\*)**, (6), (7) und R0 > 1 ist das endemische Gleichgewicht global asymptotisch stabil im Inneren von Γ.
- **Corollary 2** (S. 1530): Für f_k(S) = S/(1 + λ_k S), λ_k ≥ 0, also auch f = S, genügt statt (H*) die Bedingung **μ_k1 S_k\* − δ_k R_k\* ≥ 0** in jeder Gruppe. Das g darf dabei allgemein bleiben.
- **Lyapunov-Funktion** (S. 1519, 1525, 1527): Integralterme für S und I (bei f = S, g = I sind das G(S) und G(I)), für die Immunen ein **Quadrat** (R − R*)², dazu ein Quadrat der Gruppengröße. Kein G(R).

### Zu (H): I/g(I) oder g(I)/I?

Im gedruckten Text steht **I_k/g_k(I_k)**, an beiden Stellen auf S. 1512 (am Seitenbild geprüft). Das ist die übliche Bedingung. Nur die Textfassung des PDF verdreht den Bruch. Der Beweis benutzt genau das:

- S. 1515–1516: g_k(I) ≤ g_k'(0) I.
- S. 1521–1522: (1 − g(I*)/g(I)) (g(I)/g(I*) − I/I*) ≤ 0. Das gilt, wenn g steigt und I/g(I) steigt.

**Streng genommen ist g(I) = I ausgeschlossen**, denn dann ist I/g(I) konstant, nicht streng steigend. Die Arbeit nennt g(I) = I aber selbst als Beispiel (S. 1512) und
versteht sich als Verallgemeinerung von Muroya, Enatsu, Kuniya 2013. Das „streng“ ist wohl ein Versehen. Die Ungleichung oben braucht es nicht, der Schluss auf I_k = I_k* im Fall dU/dt = 0 (S. 1529–1530) müsste dann aber
anders begründet werden [E].

## 3. Was dort offen heißt

1. **Remark 3, S. 1530:** ob die globale Stabilität des endemischen Gleichgewichts schon allein unter (H) folgt, also ohne (H*). Der Vergleich dort nennt (6) und (7) als Voraussetzungen von Theorem 1.
2. **Abschnitt 5, S. 1530–1531:** ob sich die Ergebnisse auf Modell (4) ohne (6) **und** ohne (H*) ausdehnen lassen.
3. **Abschnitt 5, S. 1531:** ob sie sich auf ein „multi-group SEIRS“-Modell ausdehnen lassen. Dieses Modell hat **nur ein S und ein E**. Nach der Latenzzeit verteilen sich die Infizierten auf n parallele Klassen I_i,
   jede mit eigenen Immunen R_i. Es ist also **eine** Bevölkerung mit n Infektionstypen, keine n Städte.

## 4. Was unsere Sätze davon beantworten

**In Lean** meint `SIRS.Demography.thresholdTheorem` (Klartext in `erweiterung/LEAN.md`, Teil A, Prüfung bestanden laut `pruefungen/pr-037.md`). **Behauptet** meint offene Pull Requests mit Handbeweisen, die ich nicht
nachgerechnet habe: 57 (`verallgemeinerung/todesfaelle/SATZ.md`, Satz 1, Stand 22.12.) und 52 (`verallgemeinerung/saettigung/SATZ.md`, Satz 1).

Umrechnung für den Lean-Satz [E]: b_k = μ_k N_k, x = S/N, y = I/N, z = R/N, W_kj = β_kj N_j. Beide R0 stimmen dann überein.

| Teil der Frage | In Lean | Behauptet |
|---|---|---|
| f(S) = S, g(I) = I, gleiche Sterberaten, δ_k > 0, Start mit S_k + I_k + R_k = b_k/μ_k: ohne (H\*)? | **Ja** | |
| dasselbe, Start mit anderer Gruppengröße | nein | ja, Pull Request 57 |
| f(S) = S, g(I) = I, **Tod durch die Krankheit** oder ungleiche Sterberaten, mit (6): ohne (H\*)? | nein | ja, Pull Request 57 |
| f(S) = S, g(I) = I, **ohne (6)** | nein | teilweise, Pull Request 57 nur unter der schwächeren Bedingung (A), sonst dort offen |
| **allgemeines g(I)**, f(S) = S | nein | ja, Pull Request 52, aber nur bei gleichen Sterberaten und fester Gruppengröße. Zusammen mit Todesfällen: nein |
| **allgemeines f(S)**, mehrere Gruppen | nein | nur für kleine Störungen oder unter einer Zusatzbedingung (X), sonst dort offen |
| SEIRS mit n Infektionstypen (Frage 3) | nein | nein. Unser Latenzsatz hat viele Städte mit je eigenem S und E und einem Infektionsstadium |

**Remark 3 ist damit nach keinem unserer Sätze als Ganzes beantwortet.** Die Frage dort gilt allgemeinem f und g.

Umgekehrt enthält der Lean-Satz den Fall μ = 0 (Grundmodell), den Tang, Teng und Jiang ausschließen. Mit μ = 0 wäre ihre Bedingung aus Corollary 2 für δ > 0 ohnehin nie erfüllt.

## 5. Hat jemand die Frage seit 2015 beantwortet?

**Ein ernster Kandidat, sonst nichts gefunden.**

**Luo, Zhang, Teng, Zheng 2021**, „Analysis of a general multi-group reaction–diffusion epidemic model with nonlinear incidence and temporary acquired immunity“, Math. Comput. Simul. 182, 428–455,
doi 10.1016/j.matcom.2020.11.002 **[A]**. Teng ist Mitautor beider Arbeiten.

- **Dafür, dass sie die Frage beantwortet:** mehrere Gruppen, nichtlineare Ansteckung, Immunitätsverlust. Laut Abstract ist der endemische Zustand bei R0 > 1 global asymptotisch stabil, räumlich homogen und auch im
  heterogenen Fall. Eine Zusatzbedingung nennt der Abstract nicht.
- **Dagegen:** Schon für das Aussterben nennt ein Suchauszug aus der Arbeit zwei besondere Bedingungen (A) und (B) und als Grund die Rate des Immunitätsverlusts und verschiedene Diffusionsraten. Abstracts lassen
  Bedingungen oft weg.
- **Folge:** Bis jemand den Volltext gelesen hat, darf kein Text sagen, die Frage von 2015 sei bis heute offen oder von uns zuerst beantwortet. Sind die Annahmen dort erfüllbar wie bei uns, könnte schon der räumlich
  homogene Fall unseren Satz mit Geburten enthalten [E].

| Weitere Arbeit | Was sie zur Frage sagt |
|---|---|
| Muroya, Kuniya 2014, doi 10.1016/j.aml.2014.07.005 [V, Runde 2] | **Teilantwort, von 2014:** f = S, g = I, unter (6), auch mit Tod durch die Krankheit. Andere hinreichende Bedingungen an die Raten statt (H\*), bei gleichen Sterberaten etwa δ_k + μ_k > γ_k (Einzelheiten in `2026-12-22_schneller-immunitaetsverlust.md`). Bei Tang, Teng, Jiang nicht erwähnt |
| Muroya, Kuniya, Enatsu 2015, doi 10.3934/dcdsb.2015.20.3057 [A] | hinreichende Bedingungen für kleine und für große δ_k, mit nichtlinearer Ansteckung |
| Muroya, Kuniya 2015, doi 10.1142/S1793524515500485 [A] | mehrere Gruppen, Verzögerung, unvollständige Genesung: eine hinreichende Bedingung |
| Liu, Tian 2020, J. Differ. Equ. 269, doi 10.1016/j.jde.2020.07.038 [A] | SIRS auf einem gewichteten Graphen, gekoppelt durch **Wanderung**. Endemisch global stabil bei gleichen Wanderungsraten. Anderes Modell |
| Ottaviano u. a. 2022, arXiv 2202.02993 [T] | nur unter Bedingungen, allgemeiner Fall dort offen |
| Han, Wang, Gao 2024, doi 10.1007/s00285-024-02073-0 [A] | schreibt, für SIRS mit mehreren Gruppen brauche man weitere Bedingungen neben R0 > 1 |
| Li u. a. 2026, doi 10.1007/s12190-026-02864-2 [A] | wieder unter Zusatzbedingung, der Fall ohne sie heißt dort offen |
| Gatti, Como 2026, arXiv 2604.21065v2 [V] | nennt die allgemeine Konvergenz ohne Geburten eine Vermutung |

Dass spätere Arbeiten die Frage weiter als offen oder bedingt behandeln, spricht eher gegen eine vollständige Antwort bei Luo u. a. Es beweist nichts, denn sie könnten die Arbeit übersehen haben.

**Suchweg:** Semantic Scholar, zitierende Arbeiten zu Tang/Teng/Jiang 2015 (4), Muroya/Enatsu/Kuniya 2013 und Muroya/Kuniya 2014 (Titel und verfügbare Zitatstellen), die Arbeit von 2021 (Titel) sowie die dort gelisteten Titel von Tang,
Teng, Jiang, Muroya, Kuniya und Enatsu seit 2013. Zu Tang, Teng, Abdurahman 2017 lieferte die Zitatliste nichts. Dazu Websuchen. Nicht durchsucht: MathSciNet, zbMATH, Google Scholar.

## 6. Satz für die Palomar-Texte

Vorschlag, Englisch:

> Tang, Teng and Jiang (2015) study a more general multi-group SIRS model with births, deaths and nonlinear incidence. They prove global stability of the endemic equilibrium under an additional condition,
> which for mass-action infection follows from μₖ₁Sₖ\* ≥ δₖRₖ\* in every group, and pose as an open problem whether such a condition is needed. Our theorem with births
> shows that it is not needed in one special case: mass-action infection, the same death rate for susceptible, infected and immune people, and constant group sizes. It does not cover deaths from the
> disease, unequal death rates or nonlinear incidence. A later paper by Luo, Zhang, Teng and Zheng (2021) announces global stability for R₀ > 1 in a related multi-group model. We could not read it, and it may already contain this case.

Der Satz beschreibt nur, was in Lean steht. Besteht Pull Request 57 die Prüfung, lässt er sich erweitern. Der letzte Teil muss bleiben, bis Luo u. a. 2021 gelesen ist. Ihr SEIRS-Problem sollte **nicht** als beantwortet genannt werden.

**Kurz, deutsch, für die `KURZFASSUNG.md`:** „Tang, Teng und Jiang fragten 2015, ob mehrere Gruppen auch ohne Zusatzbedingung ins Gleichgewicht laufen. Unser Satz mit Geburten bejaht das in einem Sonderfall. Ob eine Arbeit
von 2021 das schon enthält, wissen wir nicht.“
