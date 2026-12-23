# Zwei neue Netz-Ergebnisse: schon bekannt?

Stand 23.12.2026, Claude Opus 5.6. Kein Prüfurteil. „Nicht gefunden“ heißt nicht „neu“.
Verglichen mit

- **[D]** `verallgemeinerung/ohne-ordnung/DOPPELT.md`, Satz 4 (Pull Request 121, Stand `bda2b5f`): SIRS auf Netzen, jede Stadt mit a − τν ≤ 2q₁. Einfache Fassung: μS ≤ 2μI, μS ≤ 2μR und dazu ν ≤ 2γ oder μR ≤ μI.
- **[N]** `verallgemeinerung/impfung-netz/SATZ.md`, Zeilen (a) bis (c) (Pull Request 123, Stand `0835909`): SAIRS mit Impfung auf mehreren Städten, κ ≠ γ.

Beide Beweise heißen dort „behauptet“. Ich habe sie hier nicht geprüft.

Zeichen: [V] Volltext gelesen, [T] Teile gelesen, [A] nur Abstract oder Suchauszug, [E] eigene, ungeprüfte Überlegung.

## 1. Antwort

| Ergebnis | Vorweggenommen? | Größte Lücke |
|---|---|---|
| **[D] Satz 4**, SIRS auf Netzen | **Nicht gefunden.** Alle im Wortlaut bekannten Netz-Sätze mit getrennten Sterberaten verlangen μS ≤ μI und μS ≤ μR, also ohne den Faktor 2 | Luo u. a. 2021 [A], Volltext nicht erreichbar |
| **[N] (a) bis (c)**, SAIRS mit Impfung auf Netzen | **Nicht gefunden.** | Fan, Hao, Sun, Wei 2018 [A]: SEIRS mit Impfung in mehreren Gruppen. Könnte einen Teil von Zeile (b) enthalten |
| **Offene Frage aus arXiv 2202.02993** | **Keine spätere Arbeit gefunden, die sie beantwortet** | Zitate nur zum Teil mit Textstelle hinterlegt |

**Vorschlag für den Text:** „Wir haben bis zum 23.12.2026 keinen solchen Satz gefunden.“ Nicht „neu“ und nicht „erstmals“.

## 2. SIRS auf Netzen: Empfängliche sterben schneller

| Arbeit | Sterberaten je Gruppe | Bedingung für R0 > 1, alle Verläufe |
|---|---|---|
| Muroya, Enatsu, Kuniya 2013, doi 10.1016/j.nonrwa.2012.11.005 [T] | drei, mit μS ≤ min(μI, μR) | dazu δz\* ≤ μS x\* |
| Muroya, Kuniya 2014, doi 10.1016/j.aml.2014.07.005 [V] | drei, mit μS ≤ min(μI, μR) | dazu die von 2013 oder μRγ/(μR + δ) < 2μS − μI |
| Tang, Teng, Jiang 2015, doi 10.11650/tjm.19.2015.4205 [V] | drei, μS ≤ min(μI, μR). Ohne diese Ordnung dort ausdrücklich offen | dazu eine Bedingung an das Gleichgewicht |
| Li, Wang, Jin, Yan, Zhao 2026, doi 10.1007/s12190-026-02864-2 [V] | eine, dazu Tod durch die Krankheit. Für den Satz zu R0 > 1 ist er null | dS\* ≥ ξR\* oder Bedingungen an d, γ, ξ |
| Gatti, Como 2026, arXiv 2604.21065 [T] | keine Geburten und Sterbefälle | nur Sonderfälle |
| **Luo, Zhang, Teng, Zheng 2021**, doi 10.1016/j.matcom.2020.11.002 [A] | nicht bekannt | der Abstract nennt keine Bedingung, siehe `2026-12-22_luo-2021.md` |

- **Der Faktor 2 bei Muroya und Kuniya ist ein anderer [E].** Ihre Bedingung enthält 2μS − μI, gilt aber nur zusammen mit μS ≤ min(μI, μR). Schneller sterbende Empfängliche erfasst sie nicht.
- **Eine Stadt:** Dort ist mehr bekannt als [D] braucht, ohne Impfung sogar für beliebige positive Sterberaten (Tang u. a. 2017, siehe `2026-12-22_ohne-ordnung.md`). Der mögliche Gewinn von [D] liegt nur bei mehreren Städten.
- **Andere Netzmodelle:** Liu und Tian 2020, doi 10.1016/j.jde.2020.07.038 [A], zeigen globale Stabilität für SIRS auf einem gewichteten Graphen, wenn alle Gruppen gleich schnell wandern. Dort ziehen Menschen um, hier wirkt nur die Ansteckung zwischen Städten.
  Arino und van den Driessche, arXiv 2611.01555 vom November 2026 [T], nennen für ihr Wandermodell Eindeutigkeit und globale Stabilität des endemischen Gleichgewichts ungelöst.
- **Methode:** Ein Vergleich der Immunen mit einem wandernden Zielwert statt mit z\* ist mir in den gelesenen Arbeiten nicht begegnet. Danach gezielt gesucht habe ich nicht.

## 3. SAIRS mit Impfung auf mehreren Städten

**Der Ausgangspunkt, arXiv 2202.02993v2 [T].** Übergang, Genesung und Immunitätsverlust sind dort in allen Gruppen gleich. Global bewiesen sind der Fall ohne Immunitätsverlust (Theorem 14) und gleiche Genesungsraten unter zwei Zusatzbedingungen (Theorem 15).
Der Fall verschiedener Genesungsraten mit Impfung heißt dort offen. arXiv führt keine Fassung nach v2 vom 22.05.2023. Die Druckfassung (doi 10.1002/mma.9303) habe ich nicht verglichen.

**Zitierende Arbeiten:** 14 bei Semantic Scholar, nach Titel und hinterlegter Textstelle durchgesehen. Keine beantwortet die Frage. Die zwei nächsten:

- **Liu, Jiang 2025**, „Dynamical analysis of a multi-group SAIRS epidemic model with log-normal standard Ornstein-Uhlenbeck process and vaccination“, Adv. Contin. Discrete Models, doi 10.1186/s13662-025-04042-3 [A].
  Dasselbe Modell mit Zufallsstörung. Der Abstract nennt für das Modell ohne Zufall nur **lokale** Stabilität, gezeigt über das linearisierte System. Für die Existenz des Gleichgewichts verweist die Arbeit auf Ottaviano u. a.
  Ein Suchauszug spricht von einem Abschnitt zur globalen Stabilität des Modells ohne Zufall. Ob dort ein globaler Satz steht und unter welchen Bedingungen, ist **nicht geklärt**. Die Arbeit ist frei, von hier aber nicht abrufbar.
- **Li u. a. 2026** (Tabelle oben) [V]: nur eine Klasse Infizierter, keine Impfung.

**SEIRS mit Impfung in mehreren Gruppen: Fan, Hao, Sun, Wei 2018**, doi 10.1142/S1793524518500067 [A].

- Laut Abstract globale Stabilität für eine Gruppe, für stark zusammenhängende und für andere Netze. Bedingungen nennt er nicht.
- SEIRS ist in [N] der Fall κ = 0 ohne Ansteckung aus dem ersten Stadium und fällt dort unter Zeile (b). **Zeile (b) kann also zum Teil bekannt sein.**
- [E] Gegen einen Satz ohne Bedingungen spricht: Ottaviano u. a. zitieren die Arbeit und nennen den allgemeinen Fall trotzdem offen. Das ist ein Indiz, kein Beleg, denn SEIRS erwähnen sie dabei nicht als Ausnahme.
- Zeile (a) (κ ≥ γ > 0) kann SEIRS nicht enthalten, denn dort ist κ = 0.

**Fremdes Lean-Projekt:** Pull Request 41738 in `facebookresearch/atlas-lean` formuliert Sätze aus 2202.02993 nur als Aussagen, ohne Beweis (Suchauszug und automatische Zusammenfassung, nicht am Original gelesen). Ein Beweis der offenen Frage war über die Websuche nicht zu finden.

## 4. Volltexte, die weiterhelfen würden

1. **Fan, Hao, Sun, Wei 2018:** https://www.worldscientific.com/doi/abs/10.1142/S1793524518500067. Zu klären: Bedingungen im Satz über das endemische Gleichgewicht, vor allem an Impfung und Immunitätsverlust. Wichtig für [N].
2. **Liu, Jiang 2025, frei zugänglich:** https://link.springer.com/article/10.1186/s13662-025-04042-3. Zu klären: Abschnitt 2, lokal oder global, und mit welchen Bedingungen. Wichtig für [N].

Luo u. a. 2021 bleibt die Lücke für [D]. Justus hat den Volltext am 22.12.2026 nicht gefunden, bitte nicht erneut darum bitten.

## 5. Suchweg und Lücken

- Semantic Scholar: Arbeiten, die 2202.02993, 2604.21065, Muroya u. a. 2013, Muroya und Kuniya 2014, Enatsu, Kuniya, Muroya 2015, Luo u. a. 2021, Li u. a. 2026 und Fan u. a. 2018 zitieren. Bei Muroya u. a. 2013 (86 Arbeiten) und Enatsu u. a. 2015 (4) nur die Titel ab 2019, sonst alle Titel. Von drei freien Suchen gelang eine, zwei scheiterten an der Abfragegrenze.
- alphaXiv: SIRS und SAIRS mit mehreren Gruppen, dazu eigens ab Mai 2026. 13 erweiterte Websuchen und eine einfache.
- **zbMATH antwortete heute nicht.** Am 22.12.2026 ergaben „multi-group SIRS“ und „multigroup SIRS“ je 7 Treffer, keiner davon mit dieser Aussage (`2026-12-22_luo-2021.md`).
- Nicht durchsucht: MathSciNet, Google Scholar, IEEE Xplore, chinesische Datenbanken. Ein Satz mit anderen Worten für dasselbe Modell kann mir entgangen sein.
