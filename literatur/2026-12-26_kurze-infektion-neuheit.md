# Kurze Infektion, langer Schutz: Gibt es den Satz schon?

Suche am 26.12.2026 von 23:40 bis 24 Uhr deutscher Zeit, Claude Opus 5.6. Kein Prüfurteil, von keinem Mathematiker gelesen. Am 27.12. nach den Befunden aus `pruefungen/pr-345.md` überarbeitet und um Banasiak und M'pika Massoukou 2014 im Volltext ergänzt (PDF von Justus). „Nicht gefunden“ heißt nicht „gibt es nicht“.
Ergänzt `2026-12-25_alter-sirs-neuheit.md` (dort die ausführliche Tabelle zu SIRS mit Alter) und `2026-12-26_alter-lean-repos.md`.

[V] = einschlägige Abschnitte im Volltext gelesen, [A] = nur Abstract oder Referat, [S] = nur Suchauszug, [E] = eigene Überlegung, ungeprüft, [D] = Angabe von Dot, über Justus erhalten, von mir nicht nachgesehen.

**Gesucht wurde nach** (Modell von Okuwa, Inaba und Kuniya 2019, trennbare Kontakte):
- **Satz 1:** Mit γ₀ = kleinste Genesungsrate und δ₀ = größter Schutzverlust, γ₀ ≥ δ₀, gibt es höchstens ein Gleichgewicht, dessen Ansteckungskraft in jedem Alter höchstens (√γ₀ − √δ₀)² ist (`verallgemeinerung/altersstruktur-realismus/BERICHT.md`, Abschnitt 3).
- **Satz 2** (Zweig `claude/project-thread-a7dsva`, noch nicht auf `main`): genau ein Gleichgewicht, wenn R0 > 1 ist und die Ansteckungskraft selbst bei vollständig infizierter Bevölkerung in jedem Alter höchstens γ₀ + (√γ₀ − √δ₀)² wäre.

## 1. Ergebnis

1. **Weder den Satz noch etwas Stärkeres habe ich gefunden**, weder für stetiges Alter noch für Altersgruppen mit Übergang, und auch nicht in fremden Lean-Repos.
2. **Bekannt oder leicht ist die Fassung ohne Zahl:** „Bei genügend kleiner Ansteckungskraft gibt es höchstens eines.“ Okuwa u. a. 2019 zeigen bei trennbaren Kontakten die Verzweigung nach vorn bei R0 = 1 (Proposition 3.9 [V]).
   Von Eindeutigkeit sagen sie dort nichts, sie lässt sich aber laut Prüfer aus dem Beweis ablesen: Nahe null gibt es nur eine Lösungskurve, und sie steigt mit R0.
   Es geht auch in zwei Zeilen [E]: In erster Näherung fehlen genau so viele Empfängliche, wie infiziert oder immun sind, also fällt Φ bei J = 0, ohne Bedingung an die Raten.
   **Eigenständig sein könnten nur die ausdrücklichen Grenzen in Satz 1 und 2 und ihr Beweis**, nicht der Gedanke, dass kleine Ansteckungskraft Eindeutigkeit bringt.
3. **Belegt ist die Neuheit nicht.** Fünf Arbeiten zu SIRS oder SEIRS mit Alter kenne ich nicht im Volltext, sondern nur aus Abstract, Titel oder fremder Angabe (Abschnitt 4). Eine davon, Khan und Zaman 2018, meldet laut Abstract Eindeutigkeit bei jedem R0 > 1.
4. **Nebenfund, wichtig für andere Texte:** Cai, Lei und Wang 2025 ist jetzt gelesen. Es hat Lebensalter, trennbare Kontakte und **keine** Todesfälle durch die Krankheit, und es meldet mehrere Gleichgewichte bei R0 < 1 (Abschnitt 3).

## 2. Die nächsten Arbeiten

| Arbeit | Lesestand | Bedingung für Eindeutigkeit | Verhältnis zu Satz 1 und 2 |
|---|---|---|---|
| Okuwa, Inaba, Kuniya 2019, 10.3934/mbe.2019304 | [V] | keine. Eindeutigkeit offen gelassen, auch bei trennbaren Kontakten | dasselbe Modell. Verzweigung nur nahe R0 = 1, ohne Zahl und ohne Aussage zur Eindeutigkeit |
| Djaoue u. a. 2026, arXiv 2603.15201 | [V] | kein Schutzverlust (Theorem 6) oder keine Altersabhängigkeit (Theorem 7) | keine Bedingung an die Größe der Raten. Die Einleitung nennt die Frage im Modell ohne Mücken offen |
| El-Doma 2006 | [V] | nur bei lebenslanger Immunität | Sein Theorem 11 braucht „genügend kleine“ Ansteckungskraft, betrifft aber lokale **Stabilität**, nicht die Anzahl |
| Cha, Iannelli, Milner 1998, 10.1016/S0025-5564(98)10006-8 | [S] | **ungesichert**, laut Suchauszug zur Verlagsseite (dort „Theorem 4.2“, nicht aus dem Abstract). SIR: Ansteckungsfähigkeit geteilt durch Genesungsrate, mal Überleben, steigt mit dem Alter nicht | kein Schutzverlust, Bedingung an den Verlauf, nicht an die Größe |
| Cha, Dissertation Purdue | [S] | SIR, trennbar: Genesungsrate fällt mit dem Alter nicht | wie oben |
| Cha 2002 und 2007, 10.4134/CKMS.2002.17.1.175 und 10.4134/CKMS.2007.22.4.597 | 2002 [S], 2007 nur Titel | SIR mit Ansteckung von außen, 2002 ohne Übertragung bei Geburt | kein Schutzverlust, 2007 ungeklärt |
| Banasiak, M'pika Massoukou 2014, 10.3934/dcdsb.2014.19.2383 | [V] | keine, Gleichgewichte mit Infektion kommen nicht vor | kein Vorläufer: trotz des Namens SIRS **kein Schutzverlust**, und die Infektion verschwindet. Einzelheiten unter der Tabelle |
| Benkhaled, Yadi 2025, „On a slow-fast SEIRS model structured in age“ | Titel (zbMATH 8250827) und [D] | unbekannt | laut Dot im Konferenzabstract von 2024 zwei Altersgruppen, fünf Gleichungen, mit Tikhonovs Satz auf ein ebenes Modell zurückgeführt. Einordnung unter der Tabelle |
| Yin u. a. 2020, 10.3390/math8030455 | [A] | SEIRS mit Alter und Verzögerung | wird im Abstract auf gewöhnliche Gleichungen zurückgeführt, spricht von einem Gleichgewicht. Bedingungen nicht gesehen |
| Gatti, Como, arXiv 2604.21065 | [V] | feste, zusammenhängende Gruppen ohne Altern: bei R0 > 1 immer genau eines | stärker, aber nur ohne Wechsel der Gruppe |
| Muroya, Kuniya 2014, 10.1016/j.aml.2014.07.005 | [V] | mehrere Gruppen, „large recovery rates δ_k“ | **klingt ähnlich, meint aber das Gegenteil:** δ ist dort der Schutzverlust, der schnell sein muss. Ohne Altern |
| Tudor 1985, 10.1016/0025-5564(85)90081-1 | [V] | Altersgruppen mit Übergang: Bei Schutzverlust keine Aussage zum Gleichgewicht mit Infektion | kein Vorläufer |

**Banasiak und M'pika Massoukou 2014, ganz gelesen.**
- **Modell (Gleichungen 1 bis 3):** stetiges Alter, Kontakte K(a, a′) beliebig, nicht nur trennbar. Infizierte werden mit Rate δ(a) wieder empfänglich oder mit Rate γ(a) **dauerhaft** immun. Von der Immunität führt kein Weg zurück. Nur Neugeborene immuner Eltern können empfänglich sein. Das ist eine Mischung aus SIS und SIR, nicht unser Modell. Achtung: δ ist dort eine Genesungsrate, kein Schutzverlust.
- **Aussage (Theorem 1.1):** Beide Genesungsraten werden durch ein kleines ε geteilt, die Ansteckung bleibt unverändert. Wächst die Bevölkerung nicht, so klingen die Infizierten für genügend kleines ε exponentiell ab, und die Lösung wird für alle Zeiten durch zwei lineare Gleichungen angenähert. Eine Zahl für „genügend klein“ steht nicht da.
- **Gegenüber Satz 1 und 2:** keine Aussage zu Anzahl oder Eindeutigkeit von Gleichgewichten mit Infektion und keine Bedingung, die Raten miteinander vergleicht. In diesem Grenzfall geht R0 gegen null [E], während unsere Sätze gerade bei R0 > 1 etwas sagen.

**Benkhaled und Yadi 2025, vorläufig.** Den Konferenzabstract konnte ich nicht öffnen (univ-bejaia.dz ist von hier gesperrt), und ob er denselben Inhalt hat wie das Buchkapitel, ist offen. Stimmt die Angabe [D], so geht es um zwei Altersgruppen und eine Näherung bei getrennten Zeitskalen, nicht um stetiges Alter.
Ein Satz mit ausdrücklicher Grenze an die Raten ist danach nicht zu erwarten [E]. Das ebene Modell könnte aber eine Eindeutigkeitsaussage für zwei Altersgruppen enthalten. **Ausgeschlossen ist das nicht.** Ein Vortrag derselben Autoren von 2025 behandelt laut Suchauszug mit derselben Methode ein SIS-Modell, also ohne Immunität.

Bei Altersgruppen mit Übergang und Schutzverlust fand ich sonst nur Modelle zu einzelnen Krankheiten, nach Titel und Auszug ohne solchen Satz.

## 3. Nebenfund: Cai, Lei, Wang 2025

„Backward Bifurcation of an Age-Structured Epidemic Model with Partial Immunity“, Int. J. Bifurcation Chaos 35(8), 2550095, 10.1142/S0218127425500956, frei unter <https://par.nsf.gov/servlets/purl/10628377> [V]. Im Bericht vom 25.12. stand es noch als ungeklärt.

- **Modell:** Lebensalter, trennbare Kontakte c(a)·β(u), Genesungsraten nach Alter, keine Todesfälle durch die Krankheit. Wer einmal infiziert war, bleibt für immer **weniger empfänglich** (Faktor σ < 1), ist aber nach der Genesung sofort wieder ansteckbar. Ein Teil 1 − p der Neugeborenen ist von Geburt an ebenso teilgeschützt. Schutzverlust kommt nicht vor.
- **Aussagen:** bei R0 > 1 mindestens ein Gleichgewicht (Theorem 4.1), bei R0 < 1 nahe 1 mindestens zwei, falls eine Größe U positiv ist (Theorem 4.2). Zur Eindeutigkeit nichts. Ein Zahlenbeispiel enthält die Arbeit nicht. Der Prüfer hat eines gerechnet (Gleitkomma, kein Beweis, `pruefungen/pr-345.md`): zwei Gleichgewichte bei R0 = 0,5, 0,8 und 0,95. Er fand auch einen fehlenden Term in ihrer Formel (21).
- **Folge:** Unser Modell ist es nicht, Satz 1 und das Gegenbeispiel bleiben unberührt. Aber „mehrere Gleichgewichte trotz trennbarer Kontakte und ohne Todesfälle“ ist damit **als allgemeine Aussage** nicht mehr unsere. Eng bleibt: mehrere bei **R0 > 1** im einfachen SIRS-Modell.

## 4. Was ungelesen ist und entscheiden könnte

Nach Wichtigkeit. Zu 1 und 4 hat Justus über Dot gesucht und keinen freien Volltext gefunden, bitte nicht erneut fragen.

1. **Khan, Zaman 2018**, „Asymptotic behavior of an age-structured SIRS endemic model“: <http://acmij.az/view.php?id=475&lang=az&menu=journal> (nur Abstract, Volltext laut Bericht vom 25.12. nur bezahlt. Laut Dot bietet auch das Verlagsarchiv nur den Abstract [D], von hier ist die Seite gesperrt).
2. **Li, Gupur 2004**, SIRS mit Alter und Impfung: <https://www.aimsciences.org/article/doi/10.3934/dcdsb.2004.4.643>. Laut Abstract nur Existenz.
3. **Gupur, Zhu, Li 2004**, „Analysis of an Age Structured SEIRS Epidemic Model with Varying Total Population Size and Vaccination“: <https://link.springer.com/article/10.1007/s10255-004-0145-3>. **Neu auf der Liste.** Kein Abstract gesehen, die Seite antwortet mit Fehler 503.
4. **Benkhaled, Yadi 2025**, SEIRS mit Alter in zwei Zeitskalen, Buchkapitel: <https://doi.org/10.1007/978-3-031-90510-0_13>. Kein Abstract gesehen, die Seite antwortet mit Fehler 503. Der Konferenzabstract von 2024 steht laut Dot hier auf Seite 39 [D]:
   <https://www.univ-bejaia.dz/lamos/images/editions/Conference-on-Research-in-Computer-Science-and-Applied-Mathematics.pdf>.
5. **Yin u. a. 2020**, SEIRS mit Alter und Verzögerung, frei: <https://www.mdpi.com/2227-7390/8/3/455>. Nur Abstract, die Seite ist von hier gesperrt.

Erledigt: Banasiak und M'pika Massoukou 2014 (Abschnitt 2). Ihre Quelle [11], die Dissertation von M'pika Massoukou (UKZN 2013), ist von hier gesperrt und nicht gelesen:
<https://researchspace.ukzn.ac.za/bitstreams/ef44b94a-2068-49a0-8e3e-215659ff0f42/download>.

Weniger wichtig: Inabas Buch von 2017, Kapitel 6 (SIR mit Alter), <https://link.springer.com/chapter/10.1007/978-981-10-0188-8_6>.

## 5. Fremde Lean-Repos

- `facebookresearch/atlas-lean`: Hauptzweig unverändert `59c1512`. Die Sammlung von heute Vormittag (15.716 Dateifassungen) wurde neu nach Eindeutigkeit bei SIRS, SEIRS, Schutzverlust und Reinfektion mit Alter, Gruppen oder Netz durchsucht. Dazu 109 seitdem neue oder geänderte Pull Requests nach Titel, die zur Epidemiologie nach Dateinamen.
  **Am nächsten:** `NetworkSIRSWanted.lean`, Zielaussage „genau ein Gleichgewicht“ für SIRS auf einem festen Netz, dort nicht bewiesen, kein Alter. `MultiGroupSAIRSGlobalStabilityWanted.lean` (Pull Request 41738), ebenso nur Ziel. Bei Alter mit Schutzverlust nur das Malariamodell, dessen Eindeutigkeit ohne Schutzverlust als Ziel dasteht.
- `lefttosolve-bio/left-to-solve-biology`: Hauptzweig unverändert `40df138`, 30 neue Pull Requests, Titel gelesen und nach SIRS, Altersstruktur, Altersgruppen und Schutzverlust durchsucht. Nichts zu Alter.
- Eine Websuche nach Lean, SIRS, Alter und Eindeutigkeit brachte nur Bekanntes. Fremder Code wurde nur gelesen, nicht übersetzt.

## 6. Vorschlag für den Eintrag

> For levels close to zero, uniqueness can be read off from the proof of the forward bifurcation at R0 = 1 in Okuwa, Inaba and Kuniya (2019, Proposition 3.9). They do not state it and give no bound. We did not find an explicit bound of this kind in a limited search. Several papers on age-structured SIRS and SEIRS models were available to us only as abstracts or not at all.

## 7. Wie gesucht wurde

- **zbMATH** (21 Anfragen nach Titel und Abstract, eine davon ohne Antwort), **alphaXiv/arXiv** (3), **Websuche** (19), **PubMed** (1), **Semantic Scholar** (5 Anfragen, davon 3 abgewiesen, dazu zitierende Arbeiten zu sechs Arbeiten, nach Titel).
- **Begriffe:** SIRS, SEIRS, age-structured, chronological age, age groups, multigroup, waning / temporary immunity, loss of immunity, reinfection, uniqueness, at most one, unique endemic, force of infection, sufficiently small, recovery rate, short infectious period, fast recovery, singularly perturbed, slow-fast, separable / proportionate mixing.
- **Lücken:** Google Scholar, MathSciNet und chinesischsprachige Zeitschriften nicht durchsucht. ScienceDirect, MDPI, ResearchGate, KoreaScience und kurims.kyoto-u.ac.jp sind von hier gesperrt, Springer antwortete mit Fehler 503. Bei vielen zbMATH-Einträgen fehlt der Abstract. Ein Satz in einem Nebensatz oder Anhang fällt durch.
- **Nachtrag 27.12.:** drei Websuchen zu Benkhaled und Yadi sowie Khan und Zaman, ohne neuen Volltext. acmij.az, univ-bejaia.dz und univ-sba.dz sind von hier gesperrt.
- Kein Sicherheitsfilter hat eine Suche gestoppt.
