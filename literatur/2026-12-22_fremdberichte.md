# Literaturwache vom 22.12.2026, Runde 4: zwei fremde Literaturberichte am Original geprüft

**Anlass:** Justus hat zwei Literaturberichte anderer Modelle hochgeladen. Sie gelten hier als Hinweise, nicht als Belege.

**Antwort:** Eine Arbeit, die den Netzwerksatz ganz vorwegnimmt, wurde **nicht gefunden**. Aber der Term G(z) = z − z* − z* ln(z/z*) für die Immunen, den die jetzige
Funktion V benutzt (`erweiterung/SATZ.md`), ist für **eine** Population **bekannt**. **Neuheit bleibt unbekannt**, denn wichtige Arbeiten sind ungelesen (Abschnitt 3).

| Frage | Ergebnis |
|---|---|
| d'Onofrio u. a.: Quadrat oder Logarithmus? | **Beides stimmt.** Vorabfassung 2018: Quadrat, mit Bedingung. Druckfassung 2019: G(R), ohne Bedingung außer R0 > 1 |
| Liu u. a. 2024 | Angaben des Berichts stimmen. G(R) kommt vor, fällt aber ohne Rückfall weg |
| Tang, Teng, Abdurahman 2017 | **im Original ungelesen** |
| SAIRS 2023, Yang 2017, Fan 2018, Muroya 2015 | **alle im Original ungelesen**, nur Abstracts |
| Neue Suche | kein Satz ohne Bedingungen gefunden. **Ein neuer ungelesener Titel**: Tang, Teng, Jiang 2015 (SIRS, mehrere Gruppen) |

Leseart: **[V]** Modell, Satz und Beweis zur endemischen Lage im Original gelesen, **[T]** in Teilen, **[A]** nur Abstract oder Suchauszug, **[F]** nur aus dem hochgeladenen Bericht,
**[E]** eigene Überlegung, ungeprüft. Fremde Beweise wurden gelesen, nicht unabhängig geprüft.

## 1. d'Onofrio, Manfredi, Salinelli

Eine Population mit schwankender Größe, Geburten, Tod durch die Krankheit und Immunitätsverlust. Gerechnet wird mit den Anteilen I und R.

| Fassung | Satz | Term für die Immunen | Bedingung |
|---|---|---|---|
| arXiv 1812.10676v1, Dezember 2018 [V] | Theorem 2 | (R − R_e)² · β/(2(ν + δR_e)) | R0 > 1 **und** β ≤ γ + ρ(γ − δ)/(1 − ρ), oder ρ ≥ 1 |
| Far East J. Math. Sci. 117 (2019), 147–160, doi 10.17654/MS117020147 [V] | Theorem 1, S. 152–153 | ω₂ (R − R_e − R_e ln R) | **nur R0 > 1** |

Dabei ist ρ = (b + α)/δ. In der Druckfassung ist V = ω₁(I − I_e − I_e ln I) + ω₂(R − R_e − R_e ln R) mit ω₁ = ω₂(ν/R_e + δ)/β. Der logarithmische Term macht also die Bedingung
der Vorabfassung überflüssig. Abschnitt 4 hat eine zweite Funktion anderer Bauart, mit Fallunterscheidung.

**Verhältnis zu uns [E]:**

- Gleich ist der Term G für die Immunen. Anders sind: eine Population statt vieler, kein Term für die Empfänglichen, andere Gewichte.
- Die Rechnung läuft auch für δ = 0 und b = 0 durch. Für eine Stadt liefert sie damit das Grundmodell mit V = G(y) + (β y*/δ) G(z), δ hier in unserer Bedeutung (Immunitätsverlust).
  Für eine Stadt ist deshalb weder der Satz noch der Term neu. Den Fall δ = b = 0 behandelt die Arbeit selbst nicht, sie setzt beide positiv voraus.
- Zum Übergang auf mehrere Städte sagt die Arbeit nichts.

## 2. Liu, Ding, Guo, Zheng 2024 [V, Abschnitte 1 bis 3]

J. Appl. Anal. Comput. 14, 2317–2336, doi 10.11948/20230376. **Eine Gruppe**, feste Größe N, Rückfall η₁ (R nach I) und Immunitätsverlust η₂, keine Geburten.
Theorem 3.2 gilt ohne Verzögerung für jedes R0 = β(η₁ + η₂)/(γη₂) > 1, ohne weitere Bedingung. Mit Verzögerung gibt es Schwingungen (Abschnitt 4).

Gleichung (3.3): V = (N/β) G(I) + (1/(2γ)) (R − R*)² + (N η₁ R*/(γ β I*)) G(R). Ohne Rückfall (η₁ = 0) verschwindet der letzte Term, und es bleibt das bekannte Quadrat. Als
Vorläufer für G(z) im reinen SIRS-Modell zählt deshalb vor allem d'Onofrio u. a. 2019.

## 3. Ungelesene Arbeiten

| Arbeit | Was bekannt ist | Kann sie unseren Netzwerksatz enthalten? [E] |
|---|---|---|
| **Fan, Hao, Sun, Wei 2018**, doi 10.1142/S1793524518500067 [A] | SEIRS mit Impfung, eine und mehrere Gruppen, stark und nicht stark zusammenhängende Netze. Bedingungen im Abstract nicht genannt | **Möglich, vor allem der Satz mit Latenzzeit.** Wichtigste Lücke |
| **Tang, Teng, Jiang 2015**, Taiwanese J. Math. 19, doi 10.11650/tjm.19.2015.4205 [A, nur Titel und ein Satz] | SIRS, mehrere Gruppen, nichtlineare Ansteckungsrate, Ansteckung zwischen den Gruppen | **Möglich, ganz oder teilweise.** Bisher in keinem unserer Berichte und in keinem der beiden fremden |
| **Muroya, Kuniya, Enatsu 2015**, doi 10.3934/dcdsb.2015.20.3057 [A] | mehrere Gruppen, Verzögerung, Rückfall. Je eine hinreichende Bedingung für kleine und für große δ_k | Teilweise möglich. Einen Satz für alle δ_k kündigt der Abstract nicht an |
| **Yang, Draief, Yang 2017**, doi 10.1002/mma.4061 [A] | SIRS auf Netzknoten, eindeutiges Gleichgewicht, „sufficient conditions“ für globale Stabilität | Teilweise möglich, ganz unwahrscheinlich. Zur Bedingung bei gleichen Raten siehe Runde 2 |
| **Essak, Boukanjime 2023**, SAIRS mit Impfung und Behandlung, doi 10.1016/j.nonrwa.2023.103887 [A] | Der Abstract nennt keine Gruppen. Endemische Stabilität nur unter Bedingungen, die er nicht nennt | Nein, soweit der Abstract zeigt: Ein Netz kommt darin nicht vor |
| **Tang, Teng, Abdurahman 2017**, doi 10.1007/s40840-016-0315-5 [F] | Laut Bericht eine Gruppe mit Geburten und Impfung. Satz 3.2 verlangt R0 > 1 und drei Bedingungen, darunter (d₁ + d₃)γ > (d₂ + d₃)η. Für die Immunen ein **Quadrat**, kein G(R) | Nach dieser Darstellung nein |

Der zweite Bericht hatte von Tang u. a. 2017 nur die ersten Seiten. Die Angaben dazu stützen sich also allein auf den ersten.

## 4. Neue Suche: Stadien, Schweregrade, Impfung, Sättigung

Gesucht waren SIRS-artige Modelle mit mehreren Gruppen und Immunitätsverlust. Kurze Suche.

| Erweiterung | Gefunden |
|---|---|
| Ansteckung in zwei Stadien, mehrere Gruppen, mit Impfung | Ottaviano u. a., arXiv 2202.02993: global nur unter Bedingungen (siehe Runde 2 und 3) |
| Zwei Stadien, **eine** Gruppe | Ottaviano u. a., arXiv 2109.05122 [T]: bewiesen für gleiche Raten beider Stadien (Theorem 12). Für β_A < δ_I als Theorem 14 veröffentlicht, nach unserer Lesart mit Beweislücke, aber nicht widerlegt (Pull Request 74, Einzelheiten in `2026-12-22_vermutung-15.md`, Abschnitt 2). Ohne Bedingung steht es dort als **Conjecture 15**. Ob das Modell von 2023 daran etwas ändert, ist ungelesen |
| Sättigung oder allgemeine Ansteckungsrate, mehrere Gruppen | Tang, Teng, Jiang 2015 und Muroya u. a. 2015, beide ungelesen (Abschnitt 3) |
| Tod durch die Krankheit, mehrere Gruppen | doi 10.1007/s12190-026-02864-2 (2026) [A]: endemische Stabilität nur unter Zusatzbedingung und laut Suchauszug nur ohne Tod durch die Krankheit; der Fall ohne die Bedingung heißt dort offen |
| Rückfall statt Immunitätsverlust, mehrere Gruppen | Wang u. a. 2014, doi 10.1080/17513758.2014.912682 [T, ohne Formeln]: Immune werden wieder ansteckend, nicht empfänglich. Global unter Annahmen an die Ansteckungsrate. Kein SIRS |
| Schweregrade (leicht, schwer) als eigene Gruppen von Infizierten, mit Immunitätsverlust | nichts gefunden |
| Mehr als zwei Infektionsstadien mit Immunitätsverlust | nichts gefunden |

Die arXiv-Listen (SIRS mit „endemic“ und „stability“; mehrere Gruppen mit SIRS, SEIRS, SAIRS, SVIRS oder „waning immunity“; je höchstens 60 Titel, nur Titel gelesen) enthielten keine
weitere Arbeit zur globalen Stabilität solcher Modelle mit mehreren Gruppen. „Nichts gefunden“ heißt nicht „offen“.

## 5. Folgen für unsere Texte

- **Nicht mehr sagen:** Die Immunen kämen in allen verwandten Arbeiten als Quadrat vor, oder G(z) sei für SIRS ungewöhnlich.
- **Weiter sagbar:** In den **gelesenen** Arbeiten zu mehreren Gruppen steht für die Immunen ein Quadrat, und die Sätze dort brauchen Zusatzbedingungen. Die ganze Funktion mit den
  Gewichten c_i und G(z_i) haben wir nicht gefunden.
- **Zu zitieren:** d'Onofrio, Manfredi, Salinelli 2019 für G(R), daneben Liu u. a. 2024.
- Der Eintrag in `2026-12-22_hauptergebnis.md` ist korrigiert. Der dort gesuchte Term z ln(z/z*) − z + z* der **alten** Funktion ist ein anderer als G(z). Für ihn gilt weiter:
  nicht gefunden.
- `erweiterung/SATZ.md`, Abschnitt 8, vermutet G(z) bei Tang u. a. 2017. Nach dem hochgeladenen Bericht steht es dort nicht, dafür bei d'Onofrio u. a. 2019.

**Stellen in Pull Request 36** (Stand `30da503`), die danach zu ändern sind. Diese Runde ändert sie nicht:

| Stelle | Änderung |
|---|---|
| `EXPLAINER.md`, „What is different here“ (Z. 121–122): Immune als Quadrat | nur noch für mehrere Städte behaupten; für eine Population G(z) bei d'Onofrio u. a. 2019 nennen |
| `EXPLAINER.md`, Tabelle, Zeile zur Funktion V (Z. 147) | ergänzen: G(z) bekannt für eine Population |
| `EXPLAINER.md`, Punkt zu Tang u. a. 2017 (Z. 168–169): „may already contain the term G(z)“ | streichen oder ersetzen durch: Term bekannt, d'Onofrio u. a. 2019 |
| `EXPLAINER.md`, Liste der ungelesenen Arbeiten | Tang, Teng, Jiang 2015 und Yang u. a. 2017 aufnehmen |
| `EXPLAINER.md`, „What the method takes from others“ und References | d'Onofrio u. a. 2019 und Liu u. a. 2024 aufnehmen |
| `KURZFASSUNG.md`, Z. 33: „behandeln die Immunen anders und brauchen Zusatzbedingungen“ | auf Arbeiten mit mehreren Städten beschränken |
| `KURZFASSUNG.md`, Z. 61: „Zwei Arbeiten konnten wir nicht lesen“ | mindestens vier: dazu Tang, Teng, Jiang 2015 und Yang u. a. 2017 |
| `lean/formalization.yaml`, Z. 24: „two related papers“ | ebenso |
| `lean/formalization.yaml`, Notiz zu Tang u. a. 2017 | „may already contain the term“ streichen |
| `lean/formalization.yaml`, Zuordnung von `SIRS.lyapunov`, `lyapunov_births`, `lyapunov_latency` | G für die Immunen als bekannt für eine Population ausweisen, Quelle d'Onofrio u. a. 2019 |
| `CHECKLISTE.md`, Z. 37 | Tang, Teng, Jiang 2015 und Yang u. a. 2017 als fehlend ergänzen |

## 6. Suchwege und Lücken

- Zwei Originale kamen über die von Justus am 22.12.2026 freigegebenen Seiten `arts.units.it` und `www.jaac-online.com`. Die PDFs liegen nicht im Repo.
- `projecteuclid.org` ist freigegeben, liefert aber statt des PDF eine Prüfseite gegen automatische Zugriffe. Sie wurde nicht umgangen. Im Browser ist Tang, Teng, Jiang 2015 laut Semantic
  Scholar frei lesbar: https://doi.org/10.11650/tjm.19.2015.4205
- `link.springer.com` ist freigegeben, leitet aber auf eine weitere, gesperrte Anmeldeseite um. Betroffen: die Arbeit von 2026 (laut Semantic Scholar frei) und Tang u. a. 2017 (Bezahlschranke).
- Weiter nicht durchsucht: MathSciNet, zbMATH, Google Scholar.
- Die Anfragen nannten Modelle, Titel und Stichworte, aber keinen Satz und keinen Beweis dieses Projekts.
