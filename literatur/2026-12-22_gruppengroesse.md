# Mischung nach Gruppengröße: was ist zum Ergebnis aus Pull Request 99 bekannt?

Stand 22.12.2026, Claude Opus 5.6. Kein Prüfurteil. „Nicht gefunden“ heißt nicht „neu“.
Verglichen mit `verallgemeinerung/gruppengroesse/SATZ.md` im Stand `654c7dc` (offener Pull Request 99, Status dort: behauptet).

Zeichen: [V] Volltext gelesen, [T] Teile gelesen, [A] nur Abstract, Referat oder Suchauszug, [Z] nur aus anderen Arbeiten bekannt, [E] eigene, ungeprüfte Überlegung.

**Nachtrag 23.12.2026:** Huang u. a. ist inzwischen als Cornell-Bericht im Volltext gelesen, siehe `2026-12-23_volltexte-huang-thieme.md`, Abschnitt 2. Die Tabelle, Abschnitt 2 und Abschnitt 6 sind angepasst.

**Wichtigste Einschränkung:** Dushoff u. a. 1998 habe ich **nicht im Volltext gelesen**. Was dort nicht steht, kann ich deshalb nicht sagen.

## 1. Antwort

| Ergebnis in PR 99 | Vorweggenommen? | Grundlage |
|---|---|---|
| Mehrere endemische Gleichgewichte durch Todesfälle, Mischung nur nach Gruppengröße (Beispiele B und T) | **Ja, im Grundsatz seit 1989**, für HIV-Modelle mit mehreren Gruppen | [A] |
| Bleiben der Krankheit bei R0 < 1, samt Mechanismus (Beispiel B) | **Ja, im Grundsatz**, Dushoff u. a. 1998 | [A], [Z] |
| Drei endemische Gleichgewichte bei R0 > 1, zwei stabil (Beispiel T) | **Nicht gefunden.** Der Bericht von Huang u. a. zeigt zwei Gleichgewichte knapp unter R0 = 1, für R0 > 1 nur mindestens eines | [V] für den Bericht |
| R0 > 1, ein **einziges** endemisches Gleichgewicht, und das ist instabil (Beispiel W) | **Nicht gefunden.** Steht nicht im Bericht von Huang u. a., die Druckfassung von 1992 ist nicht gelesen | [V] für den Bericht |
| Dauerhafte Wellen durch Todesfälle, mehrere Gruppen, ohne Verzögerung (Beispiel W, Hopf) | **Für dieses Modell nicht gefunden.** Dass Todesfälle ohne Zeitverzögerung Wellen erzeugen können, ist in einem Modell mit einer Gruppe bekannt | [A] |
| Ohne Todesfälle volle Schwelle, auch wenn die Gruppengrößen erst gegen ihren Grenzwert laufen (Satz 1) | **Nicht gefunden.** Der Schritt vom Grenzsystem zum vollen Modell ist ein Standardverfahren | Abschnitt 4 |
| Kleine Todesraten (Satz 3), Bedingung je Gruppe (Satz 4) | Nicht gefunden, aber auch nicht eigens gesucht | Lücke |

Eine fremde Lösung der offenen Frage von Li u. a. 2026 habe ich nicht gefunden.

**Vorschlag für den Text:** B und T nicht als neuen Effekt beschreiben, sondern als zulässige, exakte Beispiele in diesem Modell. Für W und Satz 1 höchstens „nicht gefunden“ schreiben.

## 2. Mehrere Gleichgewichte und R0 < 1

**Nur Abstract oder Referat gelesen** (Huang u. a. inzwischen im Volltext)

- **Castillo-Chavez, Cooke, Huang, Levin 1989**, „On the role of long incubation periods in the dynamics of AIDS. Part 2: Multiple group models“, Lect. Notes Biomath. 83, 200–217, doi 10.1007/978-3-642-93454-4_9.
  Laut zbMATH ein Beispiel mit zwei Gruppen und bevorzugter Mischung und eines mit N Gruppen und Mischung nur nach Gruppengröße, beide mit mehreren endemischen Gleichgewichten. **Das ist älter als die in PR 99 genannten Quellen und fehlt dort.**
- **Huang, Cooke, Castillo-Chavez 1992**, SIAM J. Appl. Math. 52, 835–854, doi 10.1137/0152047, zuvor Cornell-Bericht BU-1071-M.
  Laut zbMATH: Mit einer Gruppe ist das endemische Gleichgewicht für R0 > 1 eindeutig und lokal stabil. Mit mehreren Gruppen werden Existenz und Stabilität untersucht, und eine globale Verzweigungsanalyse zeigt mehrere endemische Gleichgewichte.
  **Bericht im Volltext gelesen [V], 23.12.2026:** Die zwei Gleichgewichte liegen knapp unter R0 = 1. Wellen kommen im Mehrgruppenmodell nicht vor. Für Mischung nur nach Gruppengröße verweisen sie auf ein Beispiel in Appl. Math. Lett. 2 (1989), 327–331 [Z].
- **Lin 1991**, „On the uniqueness of endemic equilibria of an HIV/AIDS transmission model for a heterogeneous population“, J. Math. Biol., doi 10.1007/BF00160192.
  Laut zbMATH: n Gruppen, Mischung nur nach Gruppengröße, zwei Sätze mit Bedingungen für ein eindeutiges Gleichgewicht und ein Gegenbeispiel zu einer früheren Vermutung. **Zu vergleichen mit Satz 3 und 4**, in denen es auch um Eindeutigkeit geht.
- **Dushoff, Huang, Castillo-Chavez 1998**, J. Math. Biol. 36, 227–248, doi 10.1007/s002850050099.
  Laut zbMATH: Eine aktivere Gruppe trägt die Ansteckung und leidet weniger. Die Krankheit muss genug Menschen töten, um die Mischung der Übrigen deutlich zu verändern. Das ist der Mechanismus aus Abschnitt 1 von PR 99. PubMed hat keinen Abstract ([DOI](https://doi.org/10.1007/s002850050099)).
- **Doyle, Greenhalgh 1999**, „Asymmetry and multiple endemic equilibria in a model for HIV transmission in a heterosexual population“, doi 10.1016/S0895-7177(99)00029-1. Nur der Titel.

**Im Volltext gelesen**

- **Li u. a. 2026** [V]: nennt beide Arbeiten auf S. 3, siehe `2026-12-22_volltexte-li-tang.md`.
- **Razvan 2001**, arXiv math/0101051 [V]: eine Gruppe, SIRS mit Todesfällen und Ansteckung von außen. Zwei stabile Gleichgewichte und ein Sattel sind möglich, periodische Verläufe sind ausgeschlossen.
  Die Einleitung schreibt, mehrere Gleichgewichte **oder** Grenzzyklen seien für verwickeltere Systeme gezeigt, „such as multigroup models“, und zitiert dafür Huang u. a. 1992. Das kann sich allein auf die Gleichgewichte beziehen. Nach dem Volltext des Berichts bezieht es sich auf die Gleichgewichte, Grenzzyklen zeigt er nicht.

## 3. Dauerhafte Wellen durch Todesfälle

**Gesucht:** mehrere Gruppen, Mischung nach Gruppengröße, Todesfälle, keine Verzögerung, keine jahreszeitlichen Schwankungen. **Kein Treffer.**

Am nächsten kommen, alle nur als Abstract oder Suchauszug:

| Arbeit | Was gezeigt wird | Unterschied zu W |
|---|---|---|
| Wang, Huang, Lu, Wang 2026, „Beyond R0“, Math. Biosci. 401, 109797 (laut PubMed, [DOI](https://doi.org/10.1016/j.mbs.2026.109797)) | Hopf-Verzweigung und mögliche Dauerwellen durch Sterblichkeit **nach** der Infektion, dazu zwei Gleichgewichte bei R0 < 1 | sechs Klassen mit Impfung. Von Gruppen steht im Abstract nichts |
| „Stability and Hopf bifurcation in an epidemic model with post-infection mortality“, doi 10.3934/dcdsb.2025115 | laut Titel Wellen bei Sterblichkeit nach der Infektion | kein Hinweis auf Gruppen |
| „Persistent oscillations and backward bifurcation in a malaria model …“, 2014, doi 10.1007/s00285-014-0804-9 | Wellen und Rückwärtsverzweigung bei veränderlichen Bevölkerungen | Mensch und Mücke, keine Gruppen mit gemeinsamer Mischung |
| arXiv 0806.3424 | S-I-Modell mit Altersstruktur und Todesfällen, Stabilitätswechsel | eine Gruppe mit Altersstruktur |
| Hopf in einem Mehrgruppen-SIR, 2026, doi 10.1016/j.jmaa.2025.130061 | Wellen in mehreren Gruppen | entsteht laut Titel mit Zeitverzögerung |

**Gegenrichtung:**

- **Busenberg, van den Driessche 1991**, „Nonexistence of periodic solutions for a class of epidemiological models“ [A]: Bedingungen, unter denen es bei veränderlicher Bevölkerung und Mischung nach Anteil **keine** periodischen Verläufe gibt. Ob mehrere Gruppen erfasst sind, ist offen. Ein Widerspruch zu W ist nicht erkennbar, die Bedingungen sollten aber verglichen werden.
- **Razvan 2000**, arXiv math/0010150 [T]: zwei Klassen Infizierter in einer Bevölkerung, SIS mit Todesfällen. Für R0 > 1 ein eindeutiges Gleichgewicht, keine periodischen Verläufe. Es sind keine zwei Gruppen im Sinn von PR 99.
- **Zhang, Wahl, Yu**, arXiv 1504.05260 [T]: Wellen in Modellen mit einer Gruppe durch gekrümmte Ansteckungsrate oder begrenzte Behandlung. Rückwärtsverzweigung durch mehrere Gruppen wird mit Huang u. a. belegt, Wellen nicht.

## 4. Ohne Todesfälle, mit Gruppengrößen, die gegen einen Grenzwert laufen

**Kein Treffer** für die Aussage von Satz 1: mehrere Gruppen, Ansteckung nach Gruppengröße, Immunitätsverlust, keine Zusatzbedingung, volles Modell.

- **Li u. a. 2026** [V]: nur das Grenzsystem und nur unter Zusatzbedingungen. Nennt die Frage im Juli 2026 ungelöst (S. 37).
- **Muroya, Enatsu, Kuniya 2013**, doi 10.1016/j.nonrwa.2012.11.005 [A, nach unserer Notiz `2026-12-22_literaturwache.md` vom Prüfer im Volltext gelesen]: SIRS mit veränderlichen Gruppengrößen. Bei Immunitätsverlust nur hinreichende Bedingungen.
- **Kuniya, Muroya 2015**, doi 10.1016/j.amc.2015.05.124 [A]: SIS mit veränderlicher Gesamtbevölkerung und voller Schwelle. SIS hat keine immune Klasse, der Fall ist leichter. Welche Ansteckungsrate benutzt wird, konnte ich nicht nachsehen.
- **Guo, Li, Shuai 2006** [A]: SIR mit veränderlichen Gruppengrößen, ohne Immunitätsverlust.
- **Standardverfahren:** Für den Übergang vom Grenzsystem zum vollen Modell gibt es die Theorie der asymptotisch autonomen Systeme (Thieme 1992, [Z]).
  [E] Der eigenständige Teil von Satz 1 wäre deshalb vor allem das Grenzsystem ohne Zusatzbedingung, und das ist nach PR 99 schon durch unseren Hauptsatz abgedeckt.

## 5. Suchweg und Lücken

- **zbMATH**, mit Referaten: Titel der genannten Arbeiten, dazu Kombinationen aus multi-group, multigroup, proportionate oder preferential mixing, standard incidence, varying population, asymptotically autonomous, Hopf, periodic solutions, disease-induced mortality.
- **Semantic Scholar:** Listen der Arbeiten, die Huang u. a. 1992 (233 Einträge) und Dushoff u. a. 1998 (363 Einträge) zitieren, nach Stichworten in Titel und Zitatstelle gefiltert. Nicht jede Arbeit wurde angesehen, und Zitatstellen fehlen oft.
- **PubMed, alphaXiv, Websuche** mit denselben Stichworten.
- **Nicht durchsucht:** MathSciNet, Google Scholar.
- **Nicht erreichbar:** Der Cornell-Server verlangt eine Bestätigung, dass ein Mensch zugreift. Das habe ich nicht umgangen. SIAM, Springer, ScienceDirect und ResearchGate sind von hier nicht lesbar. Der Server der Universität Kobe ist nicht freigegeben, der Server der Tokyo University of Science brach die Verbindung ab.

## 6. Volltexte, die nur über Justus gehen

Nach Wichtigkeit. Nummer 1 ist erledigt.

1. **Huang, Cooke, Castillo-Chavez, Bericht BU-1071-M:** https://ecommons.cornell.edu/server/api/core/bitstreams/44e60d54-5bb7-41af-8a01-6a82bd6cd06c/content (dürfte im Browser frei zugänglich sein).
   **Erledigt am 23.12.2026.** Ein einziges, instabiles Gleichgewicht oder periodische Verläufe: nein. Mehrere Gleichgewichte bei R0 > 1: weder gezeigt noch ausgeschlossen.
2. **Dushoff, Huang, Castillo-Chavez 1998:** https://www.researchgate.net/publication/225420217_Backward_Bifurcations_and_Catastrophe_in_Simple_Models_of_Fatal_Diseases oder https://doi.org/10.1007/s002850050099.
   Zu klären: Welches Modell genau, und kommen Wellen vor?
3. **Lin 1991:** https://doi.org/10.1007/BF00160192. Zu klären: Wie verhalten sich die Eindeutigkeitsbedingungen zu Satz 3 und 4?
4. **Wang u. a. 2026, „Beyond R0“:** https://doi.org/10.1016/j.mbs.2026.109797. Nur für die Einordnung der Wellen.
5. Noch offen aus einer früheren Notiz: **Chen 2004**, https://www.researchgate.net/publication/227071361_An_SIRS_epidemic_model.
