# Periodische Wellen trotz R0 > 1: was ist zum Gegenbeispiel aus Pull Request 135 bekannt?

Stand 23.12.2026, Claude Opus 5.6. Kein Prüfurteil. „Nicht gefunden“ heißt nicht „neu“.
Verglichen mit `verallgemeinerung/ohne-ordnung/gegenbeispiel/SATZ.md` im Stand `5dd088c` (Pull Request 135, Status von Satz G dort: geprüft).
Nach der Prüfung in `pruefungen/pr-137.md` überarbeitet.

Zeichen: [V] Volltext gelesen, [T] Teile gelesen, [A] nur Abstract, Referat oder Suchauszug, [Z] nur aus anderen Arbeiten bekannt, [E] eigene, ungeprüfte Überlegung.

## 1. Antwort

**Das Gegenbeispiel selbst habe ich nicht gefunden:** keine Arbeit mit einem periodischen Verlauf in einem SIRS-Modell mit mehreren Gruppen, konstanten Raten, Ansteckung proportional zu S·I und verschiedenen Sterberaten.

**Es gibt aber einen nahen Verwandten, zwei Monate alt:** Li, Song, Zhang und Zhou, arXiv 2610.29062 vom 21.10.2026. Dort schwingt ein **SIS**-Modell mit ortsabhängigen, zeitlich konstanten Raten. In einer Fassung mit vier Orten ist das Gleichgewicht mit Infektion instabil. Dass Unterschiede zwischen Orten bei festen Raten das Einpendeln verhindern können, ist damit als Gedanke **nicht mehr neu**. Dort müssen Infizierte aber zusätzlich schneller wandern als Empfängliche. Näheres in Abschnitt 3.

**Auch das Phänomen „lokal stabil, aber nicht jeder Verlauf läuft hinein“ ist nicht neu.** Scarabel, Coldwell und Cassidy, arXiv 2511.09196, zeigen es 2025 numerisch für **eine** Bevölkerung mit zeitlich festen Raten. Die Ursache ist dort eine andere, siehe Abschnitt 4. Für mehrere Gruppen mit einfachem S, I, R je Gruppe habe ich es nicht gefunden.

| Teil der Aussage in PR 135 | Gefunden? |
|---|---|
| Periodischer Verlauf, viele Gruppen, SIRS, konstante Raten, Ansteckung S·I | nicht gefunden |
| Verschiedene Sterberaten als Ursache von Schwingungen in einem solchen Modell | nicht gefunden |
| Schwingungen durch Unterschiede zwischen Orten, konstante Raten | **ja**, SIS, wenn Infizierte schneller wandern als Empfängliche, mit anderer Ansteckungsformel (Oktober 2026) |
| Gleichgewicht lokal stabil, daneben eine dauerhafte Schwingung | **ja**, in einer Bevölkerung, wenn Ansteckungskraft und Immunität von der Zeit seit der Ansteckung abhängen (Scarabel u. a. 2025, numerisch) |
| Schwingungen in SIR oder SIRS aus anderen Gründen (Alter, feste Immunitätsdauer, Verzögerung, nichtlineare Ansteckung) | **ja, seit Jahrzehnten** |
| Globale Stabilität für mehrere Gruppen ohne jede Bedingung an die Sterberaten, als Satz behauptet | nicht gefunden |
| Globale Stabilität bei mehreren Gruppen als offene Frage | **ja**, schon bei gleichen Sterberaten (Lin, So 1990 und 1993) |

## 2. Was genau verglichen wurde

Der Suchauftrag fragte nach einem **instabilen** Gleichgewicht. Das behauptet PR 135 nicht. Nach dem dortigen Satz 2 bleibt das Gleichgewicht **lokal stabil**: Kleine Störungen klingen ab. Satz G sagt, dass daneben eine große umlaufende Welle existiert. Was scheitert, ist nur das Einpendeln **aus jedem** Anfangszustand.

Ob diese Welle selbst stabil ist, sagt Satz G nicht. Im milderen Beispiel mit 800 Städten ist sie nach der Nachrechnung in Pull Request 138 **instabil** (Numerik): Nach einer Störung lief dort alles ins Gleichgewicht. PR 135 widerlegt also nicht, dass **fast jeder** Verlauf sich einpendelt.

Folgen für den Vergleich:

- Eine Hopf-Verzweigung am Gleichgewicht, also das Entstehen kleiner Schwingungen, wenn sich seine lokale Stabilität ändert, ist ein **anderer Weg** zu Schwingungen. In genau diesem Modell schließt Satz 2 ihn aus. Solche Arbeiten sind Verwandte, keine Vorwegnahmen. Auch dort kann aber neben einem stabilen Gleichgewicht eine Schwingung bestehen.
- „Krankheitsbedingte Sterberaten“ trifft es nur zum Teil. In den Städten C sterben Infizierte und Immune viel schneller als Empfängliche. In den Städten M ist es umgekehrt, und das passt zu keiner tödlichen Krankheit.

## 3. Der nächste Fund: Li, Song, Zhang, Zhou, Oktober 2026

„Time-periodic solutions of an SIS epidemic model“, [arXiv 2610.29062](https://arxiv.org/abs/2610.29062) [T: Einleitung, Abschnitt 4, Teile von Anhang B]. Vorabdruck, nicht begutachtet. Die Autoren geben an, dass eine KI bei der Konstruktion geholfen hat.

**Theorem 1.1:** Auf einer Strecke mit wandernden Empfänglichen und Infizierten gibt es ortsabhängige, zeitlich konstante Raten β > γ > 0 und einen streng positiven periodischen Verlauf neben dem einzigen Gleichgewicht mit Infektion.
**Theorem 4.1:** Bei vier Orten in einer Reihe gibt es Raten mit β > γ > 0 an jedem Ort, für die das Gleichgewicht instabil ist. Bei zwei und drei Orten ist es unter dieser Bedingung und bei gleich starken Verbindungen immer lokal stabil. Einen periodischen Verlauf für vier Orte beweisen sie ausdrücklich nicht.

**Nachgerechnet:** Die veröffentlichten Zahlen für vier Orte ergeben exakt ein Gleichgewicht, und die Eigenwerte 0,6683 ± 10,4831 i stimmen (60 Stellen, eigenes kurzes Programm, nicht abgelegt). Den Beweis von Theorem 1.1 habe ich nicht geprüft.

| | Li u. a. 2026 | PR 135 |
|---|---|---|
| Modell | SIS, keine Immunität | SIRS mit Immunitätsverlust |
| Kopplung | Menschen wandern, S und I verschieden schnell | Ansteckung zwischen Städten, niemand wandert |
| Ansteckung | S·I/(S + I) | S·I |
| Geburten, Todesfälle | keine | ja, verschiedene Sterberaten |
| Gleichgewicht | bei vier Orten instabil. Neben der periodischen Lösung aus Theorem 1.1 sagt die Arbeit nichts über seine Stabilität | lokal stabil |
| Schwingung | klein, Hopf-Verzweigung | große umlaufende Welle |
| Nachweis | von Hand, bei der Verzweigung mit einem verallgemeinerten Satz über Hopf-Verzweigungen (Hooton u. a. 2017) | rechnergestützt mit Schranken |

[E] Keine der beiden Aussagen folgt erkennbar aus der anderen. Wer das Gegenbeispiel veröffentlicht, sollte diese Arbeit aber **nennen**.

Die Autoren schreiben, die Frage nach periodischen Verläufen sei von Bai, Du, Li und Zhou 2025 ausdrücklich gestellt worden (doi 10.4208/csiam-ls.SO-2024-0007) [Z].

## 4. Schwächere Vorläufer: Schwingungen aus anderen Gründen

| Arbeit | Was schwingt | Unterschied zu PR 135 |
|---|---|---|
| Scarabel, Coldwell, Cassidy 2025, [arXiv 2511.09196](https://arxiv.org/abs/2511.09196) [T] | stabiles Gleichgewicht **und** stabile Schwingung nebeneinander, Ansteckung S·I. Sie nennen Taylor und Carr 2009 ([doi 10.1007/s00285-009-0256-9](https://doi.org/10.1007/s00285-009-0256-9)) [Z] als Vorläufer mit Verzögerung | eine Bevölkerung, Ursache ist die Zeit seit der Ansteckung, Nachweis numerisch |
| Hethcote, Stech, van den Driessche 1981, [doi 10.1137/0140001](https://doi.org/10.1137/0140001) [A, Z] | Modelle mit konstanten Parametern und Rückkehr zu den Empfänglichen. Earn und McCluskey 2025 [T] führen sie als Beleg an, dass solche Modelle periodische Verläufe haben können | eine Bevölkerung, Ursache ist die Verzögerung |
| Li, Li, Hethcote 2009, [doi 10.1016/j.mcm.2008.07.033](https://doi.org/10.1016/j.mcm.2008.07.033) [A] | periodische wandernde Wellen in räumlichem SIRS mit **fester** Immunitätsdauer. Laut Abstract gibt es sie **ohne** diese Verzögerung im ähnlichen Modell nicht | überall gleiche Raten |
| Thieme 1991, [doi 10.1007/978-3-642-45692-3_10](https://doi.org/10.1007/978-3-642-45692-3_10) [A] | Gleichgewicht kann bei Altersstruktur instabil werden | SIR, Alter statt Städte |
| Andreasen, „Instability in an SIR-model with age-dependent susceptibility“ [Z] | ebenso | wie oben |
| Kuniya 2026, [doi 10.1016/j.jmaa.2025.130061](https://doi.org/10.1016/j.jmaa.2025.130061) [A] | Hopf-Verzweigung in **Mehrgruppen-SIR** | Verzögerung und Verhaltensänderung |
| Lu, Gao, Huang 2023, [doi 10.1007/s00285-023-01887-8](https://doi.org/10.1007/s00285-023-01887-8) [A] | periodische Verläufe in SIRS mit **zwei Orten** | nichtlineare Ansteckung |
| Gao, Mena-Lorca, Hethcote 1995, laut PubMed, [doi 10.1016/0025-5564(94)00071-7](https://doi.org/10.1016/0025-5564(94)00071-7) [A] | SEI mit Ansteckung S·I, veränderlicher Bevölkerung und konstanten Raten | eine Bevölkerung, kein SIRS |
| Hethcote, van den Driessche 1991, laut PubMed, [doi 10.1007/BF00160539](https://doi.org/10.1007/BF00160539) [A] | Hopf-Verzweigung | nichtlineare Ansteckung |
| arXiv [2411.02146](https://arxiv.org/abs/2411.02146) [A, T] | SIRS schwingt, wenn die Immunitätsdauer wenig streut | eine Bevölkerung |

[E] Li, Li und Hethcote 2009 ist der nächste Verwandte beim **Bild** der wandernden Welle. Ihr Ergebnis ohne Verzögerung passt dazu, dass PR 135 starke Unterschiede zwischen den Städten benutzt. Ob sie nötig sind, ist offen.

Mehrere Gleichgewichte durch Todesfälle (Huang, Cooke, Castillo-Chavez und andere) sind ein weiterer, anderer Mechanismus. Siehe `2026-12-22_gruppengroesse.md` und `2026-12-23_volltexte-huang-thieme.md`.

## 5. Behauptet jemand globale Stabilität ohne Bedingung, oder nennt sie offen?

**Als offen bezeichnet**

- **Lin, So 1990**, doi 10.1016/0895-7177(90)90264-N [A], und **Lin, So 1993** [T]: SIRS mit n Gruppen und S·I, je Gruppe **eine** Sterberate für S, I und R. Beide nennen die globale Stabilität ein bedeutendes ungelöstes Problem und zeigen sie nur unter Bedingungen, etwa bei schwachem Kontakt zwischen den Gruppen. [E] PR 135 entscheidet diese Frage **nicht**, denn dort sind die Sterberaten innerhalb einer Stadt verschieden.
- **Gatti, Como 2026**, arXiv 2604.21065 [T]: Netz ohne Geburten und Todesfälle, Einpendeln vermutet. Von PR 135 nicht berührt.
- **Earn, McCluskey 2025**, arXiv 2512.11003 [T]: offen, ob ihr Satz auf mehrere Klassen Empfänglicher ausgedehnt werden kann. Ihr Modell schließt den Rückfluss zu den Empfänglichen aus.
- **Avram, Adenane, Halanay 2022**, arXiv 2205.03700 [T]: eine Bevölkerung mit Immunitätsverlust und Todesfällen, andere Ansteckungsformel. Schon die lokale Stabilität gilt dort als offen.

**Nur unter Bedingungen bewiesen**

- **Li, Wang, Jin, Yan, Zhao 2026**, J. Appl. Math. Comput. 72, 212, [doi 10.1007/s12190-026-02864-2](https://doi.org/10.1007/s12190-026-02864-2) [T, Text der Verlagsseite]: SIRS mit n Gruppen und **krankheitsbedingten Todesfällen je Gruppe**, Ansteckung geteilt durch die Gruppengröße. Für R0 > 1 zeigen Theorem 4 bis 6 die globale Stabilität nur **ohne** diese Todesfälle und unter Bedingungen an die Raten. Schwingungen erwähnen sie in den gelesenen Teilen nicht. Die Beweise sind nicht nachgerechnet.
- **Muroya, Enatsu, Kuniya 2013**, **Muroya, Kuniya 2014**, **Tang, Teng, Jiang 2015**, **Enatsu, Kuniya, Muroya 2015**: hinreichende Bedingungen, siehe frühere Notizen. Keine widerspricht PR 135, soweit gelesen.
- **Tian u. a. 2020**, [doi 10.1016/j.jde.2020.07.038](https://doi.org/10.1016/j.jde.2020.07.038) [A]: SIRS im Netz mit Wanderung, globale Stabilität bei gleichen Wanderungsraten.

**Ohne Bedingung behauptet:** nicht gefunden für mehrere Gruppen. Für **eine** Bevölkerung mit verschiedenen Sterberaten schon (Adda, Bichara 2011; Tang, Teng, Abdurahman 2017, siehe `2026-12-22_ohne-ordnung.md`). Das widerspricht PR 135 nicht, denn dort geht es um ein Netz und nicht um eine einzelne Stadt.

## 6. Vorschlag für Texte

- Li, Song, Zhang und Zhou 2026 nennen, dazu Hethcote, Stech und van den Driessche 1981 für Schwingungen durch Verzögerung. Für das Nebeneinander von stabilem Gleichgewicht und Schwingung Scarabel, Coldwell und Cassidy 2025 nennen.
- Nicht schreiben, das Gleichgewicht sei instabil. Richtig ist: lokal stabil, aber nicht jeder Verlauf läuft hinein.
- Nicht schreiben, das Gegenbeispiel beantworte die Frage von Lin und So. Bei einer Sterberate je Stadt greift der Hauptsatz (γ, δ > 0, irreduzibles Netz), dort kann es kein solches Beispiel geben.
- Zur Neuheit höchstens: „In einer begrenzten Suche haben wir kein solches Beispiel gefunden.“

## 7. Suchwege

- **zbMATH:** SIRS mit Hopf und Mehrgruppen; Epidemie mit Patches, Hopf und SIRS; Mehrgruppen mit periodisch oder Schwingungen; „rotating wave“; SIRS und Ring; „two groups“; „sustained oscillations“ und Gruppen; heterogene Bevölkerung und Hopf; Patches mit Hopf und Wanderung; SIRS und zyklisch.
- **Zitate nach Titel (Semantic Scholar):** Muroya u. a. 2013 (86), Hethcote und Thieme 1985 (208), Lin und So 1993 (48), Gatti und Como (1).
- **alphaXiv:** 9 Suchen, auch nach periodischen Lösungen in ortsabhängigen Modellen; so fand sich arXiv 2610.29062.
- **Web:** 14 Suchen, die meisten erweitert. **PubMed:** 5 Suchen.
- Es wurde nur gesucht und gelesen. Das Gegenbeispiel kam in keiner Anfrage als Behauptung vor.

## 8. Lücken

- **Nicht durchsucht:** MathSciNet, Google Scholar, IEEE Xplore, chinesische Datenbanken.
- **Nicht im Volltext gelesen:** Thieme 1991, Andreasen, Hethcote u. a. 1981, Li u. a. 2009, Kuniya 2026, Lu u. a. 2023, Lin und So 1990, Tian u. a. 2020, Bai u. a. 2025. Bei Thieme 1991 wäre am ehesten noch eine Aussage über Gruppen mit konstanten Raten denkbar.
- **Zitate nur nach Titel** geprüft. Ein Gegenbeispiel in einer Bemerkung oder einem Zahlenbeispiel fällt so nicht auf.
- Die Arbeiten, die arXiv 2610.29062 zitieren, ließen sich nicht abfragen. Der Vorabdruck ist zwei Monate alt, das Gebiet bewegt sich gerade.
- Nach dem Nebeneinander von stabilem Gleichgewicht und Schwingung („bistability“) in Mehrgruppenmodellen wurde nicht eigens gesucht. Deshalb fehlte arXiv 2511.09196 in der ersten Fassung, der Prüfer hat sie ergänzt. Gelesen sind dort Einleitung, Modell und die Stellen zu Bild 3 und 4, nachgerechnet ist nichts. Taylor und Carr 2009 ist hier nicht gelesen.
- Eine zbMATH-Abfrage (unterschiedliche Empfänglichkeit, instabiles Gleichgewicht in Mehrgruppenmodellen) brach wegen Zeitüberschreitung ab.
- Dasselbe Ergebnis könnte in anderer Sprache stehen, etwa als Ring mit Rückkopplung, Lotka-Volterra-System oder Netz von Reaktionen. Danach habe ich kaum gesucht.
