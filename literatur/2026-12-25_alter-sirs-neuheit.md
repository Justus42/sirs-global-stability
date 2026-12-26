# Neuheit: mehrere Gleichgewichte oder Wellen bei SIRS mit Altersstruktur

Stand 25.12.2026, Auftrag 4 der Altersrunde. Verfasst von einer KI-Sitzung. Eine andere Sitzung
hat den Stand `bc54d45` gegengelesen (`pruefungen/pr-260.md`), ihre Befunde sind hier eingearbeitet. Von keinem Mathematiker geprüft.
**Nachtrag vom selben Tag:** El-Doma 2006 und Tudor 1985 sind jetzt ganz gelesen (von Justus beschafft). Khan und Zaman 2018 sind neu eingeordnet, auch
gegenüber den Ergebnissen aus Runde 12. Eine andere Sitzung hat den Nachtrag am Stand `f596ce7` geprüft
(`pruefungen/pr-282.md`), ihre Befunde sind eingearbeitet.
**Nachgetragen am 26.12.2026** (Logbuch-Thread): Ergebnisse zu Tudor aus `pruefungen/tudor-1985.md`, `verallgemeinerung/tudor-eindeutigkeit/BEWEIS.md` und `verallgemeinerung/altersstruktur-dauerwelle/BEWEIS.md`, gegengelesen in `pruefungen/pr-293.md`, `pr-303.md` und `pr-302.md`.
[V] = Volltext der einschlägigen Abschnitte gelesen, [A] = nur Abstract oder Referat, [S] = nur Suchauszug, [E] = eigene Überlegung, ungeprüft.

## 1. Ergebnis

1. **Die Frage war 2019 offen, ausdrücklich auch bei trennbaren Kontakten** (Okuwa, Inaba, Kuniya, Abschnitt 8 [V]). Djaoue u. a. schreiben
   2026, Okuwa u. a. hätten sie offen gelassen (S. 3 [V]), und nennen den allgemeinen Fall im eigenen Modell „hard to investigate“ (Abschnitt 3.5 [V]).
   **Ein Beispiel mit mehreren Gleichgewichten habe ich nicht gefunden.**
   **Die Frage ist älter als 2019:** Schon El-Doma nennt sie 2006 „an open problem“ [V], für ein größeres Modell. Es enthält unseres bei stetigen Raten, wenn man das
   Höchstalter in den Beitrag zur Ansteckung umrechnet (Abschnitt 5).
   **Eine Arbeit behauptet dem Wortlaut nach das Gegenteil unseres Beispiels:** Khan und Zaman 2018 melden für ein „age-structured SIRS endemic model“ genau
   ein Gleichgewicht mit Infektion bei R0 > 1 [A]. Ob ihr Modell unseres enthält, ist ungeklärt. Das Gegenbeispiel können sie nicht vorweggenommen haben,
   einen Teil der positiven Sätze schon (Abschnitt 5).
2. **Belegt ist die Neuheit nicht.** Mehrere Arbeiten zu SIRS mit Alter, die sie berühren könnten, waren nicht im Volltext erreichbar (Abschnitt 7).
3. **Beim Gegenbeispiel könnte nur eine enge Aussage neu sein:** mehrere Gleichgewichte mit Infektion bei R0 > 1 im einfachen SIRS-Modell mit Lebensalter **und trennbaren
   Kontakten, ohne Todesfälle durch die Krankheit**. Fünf breitere Aussagen sind nicht neu:
   - Mehrere Gleichgewichte bei Altersstruktur und allgemeinen Kontakten: Franceschetti u. a. 2012, SIR [V].
   - Mehrere Gleichgewichte bei Altersstruktur und **trennbaren** Kontakten: Breda und Visetti, S–I mit Todesfällen durch die Krankheit [V].
     Das Beispiel hat zwei Gleichgewichte mit Infektion. R0 liegt dort knapp unter 1, nach Rechnung des Prüfers bei 0,996 (Gleitkomma).
   - Instabilität bei Altersstruktur und trennbaren Kontakten: Thieme 1991, SIR [A].
   - Wellen dabei: Kuniya und Inaba 2023, SIR, mit bewiesener Hopf-Verzweigung [V].
   - Zwei stabile Niveaus **mit Infektion bei R0 > 1 in einem Malariamodell mit Alter**: Griffin 2016 [V], siehe Abschnitt 4.
4. **Zum positiven Satz aus Auftrag 2 (PR 261) habe ich keinen Vorläufer gefunden**, weder für g ≤ 2w noch für nicht fallendes b/w bei w > 0.
   **Bekannt ist der Teil w = 0 von Satz C** (lebenslange Immunität, höchstens ein Gleichgewicht): El-Doma 2006, S. 53, und Franceschetti u. a. 2012, S. 578 [V].
   Verwandte Bedingungen gibt es bei SIR und S–I. Auch das ist kein Beleg für Neuheit, siehe Abschnitt 6.
5. **Nicht neu ist, dass es zu jedem Start genau eine Lösung für alle Zeiten gibt:** Okuwa u. a. 2019, Proposition 2.2, und für stetige Raten schon El-Doma 2006,
   Theorem 2 [V]. Ein Lean-Beweis davon wäre eine Formalisierung, kein neuer Satz.
6. **Tudor vermutete 1985**, dass bei lebenslanger Immunität mit Altersgruppen genau ein Gleichgewicht alles anzieht. Einen Beweis oder eine Widerlegung für genau
   sein Modell habe ich in der Literatur nicht gefunden. Unsere Sätze entscheiden sie nicht. **Die Hälfte zur Stabilität ist in
   Tudors Allgemeinheit widerlegt**, durch zwei geprüfte Beispiele mit drei Gruppen (Abschnitt 5, `pruefungen/tudor-1985.md`). Hethcote 2000 nannte die Möglichkeit schon, ohne Beispiel.
   **Die Hälfte zur Eindeutigkeit ist ebenfalls widerlegt**, durch geprüfte Beispiele mit vier Gruppen (`verallgemeinerung/tudor-eindeutigkeit/BEWEIS.md`).

## 2. Die beiden Ausgangsarbeiten

### Okuwa, Inaba, Kuniya 2019, MBE 16(5), 6071–6102, 10.3934/mbe.2019304 [V]

SIRS mit Lebensalter a in [0, ω), ohne Mücken. γ(a) Genesung, δ(a) Verlust der Immunität, β(a, σ) Übertragung von Alter σ auf Alter a.

| Voraussetzung | Wortlaut sinngemäß |
|---|---|
| Alter | Höchstalter ω endlich, μ lokal integrierbar, ∫ μ über [0, ω] = ∞ (niemand überlebt ω) |
| Raten | m, γ, δ, β beschränkt und nichtnegativ. **Stufenfunktionen sind erlaubt**, δ = 0 auch |
| Bevölkerung | im Gleichgewicht, Nettoreproduktion 1, keine Todesfälle durch die Krankheit, alle Neugeborenen empfänglich |
| Annahme 3.3 (1) | Es gibt δ0 > 0 und eine Zahl β > 0 mit β(a, η) ≥ β für fast alle a und alle η in (ω − δ0, ω) |
| Annahme 3.3 (2) | β im Mittel stetig in a, gleichmäßig in η |
| Annahme 3.8 | trennbar: β(a, σ) = β1(a) β2(σ). Nur in Teilen der Arbeit |

**Folge für unser Beispiel:** Wegen 3.3 (1) muss β1 überall mindestens eine positive Schranke haben, und **die Ältesten kurz vor ω müssen anstecken
können**. Auch eine konstante Sterberate passt nicht, weil ∫ μ bis ω unendlich sein muss. Das Beispiel aus Auftrag 1 ist inzwischen so gewählt, dass es
beides erfüllt (`verallgemeinerung/altersstruktur-gegenbeispiel/BEWEIS.md`, Abschnitt 5).

Bewiesen dort:
- R0 > 1: mindestens ein Gleichgewicht mit Infektion. R0 ≤ 1: keines (Theorem 3.7). R0 < 1: Infektion stirbt aus (Theorem 4.6).
- Trennbar: Verzweigung nach vorn bei R0 = 1 (Proposition 3.9), das abzweigende Gleichgewicht ist für R0 nahe 1 lokal stabil (Theorem 4.8).
  Bei R0 > 1 bleibt die Infektion erhalten (Theoreme 5.4 und 5.6).

Offen dort, Abschnitt 8 wörtlich: „different from the SIR model, we have not yet known whether the endemic steady state is unique or not **even in the
separable mixing case**, because the characteristic equation […] is complex, and not monotone. The number of endemic steady states and their stability
should be investigated in future.“ Die Angabe aus Auftrag 1 stimmt also.

### Djaoue, Richard, Perasso, Damakoa, arXiv 2603.15201 (16.03.2026) [V]

Erschienen in Nonlinear Anal. RWA 94, 104716, 10.1016/j.nonrwa.2026.104716. Gelesen habe ich die arXiv-Fassung, nicht die Zeitschriftenfassung.
SIRS beim Menschen mit Alter a in [0, ∞), Mücken S und I. λ_h(t, a) = β_v(a) I_v(t), λ_v(t) = ∫ β_h(a) i_h(t, a) da. Bauart also von selbst trennbar.

- **Annahme 1:** μ_h(a) ≥ μ0 > 0 fast überall, μ_v ≥ μ0, Zuströme positiv, alle Raten in L∞ und nichtnegativ. Todesfälle durch die Krankheit δ(a) erlaubt.
- **Annahme 2:** Jemand kann sich anstecken und später Mücken anstecken (ein Doppelintegral ist positiv).
- **Kein Höchstalter und keine Bedingung an die Ältesten [E]:** Stufenraten, konstantes μ und h = 0 im hohen Alter sind erlaubt. Die Raten passen hier
  leichter als bei Okuwa u. a. Die Gleichung für das Gleichgewicht ist aber eine andere: Infizierte Mücken verringern die Zahl der empfänglichen. Ein Beispiel ohne
  Mücken überträgt sich daher nicht von selbst. Auftrag 1 behandelt den Fall eigens (Satz 2 dort).
- **Achtung beim Umrechnen [E]:** R0 trägt in (15) eine Wurzel. Für die Schwelle 1 ist das gleichgültig, für Zahlenangaben nicht. R0 ≈ 1,32 in der Vorlage braucht
  deshalb die Angabe, welche Fassung gemeint ist.

Bewiesen: Bei R0 ≤ 1 stirbt die Infektion aus. Bei R0 > 1 ist das Gleichgewicht mit Infektion eindeutig, wenn r_2 = 0 (Theorem 6) oder wenn β_h, β_v, r_1, r_2
und μ_h nicht vom Alter abhängen (Theorem 7). Lokale Stabilität nur, wenn **beides zugleich** gilt (Theorem 8).
Offen: Eindeutigkeit bei r_2 ≠ 0 mit Alter („hard to investigate in the general case“, Abschnitt 3.5), Stabilität sonst. Der Abstract sagt, Simulationen
**legten globale Stabilität nahe**. Grundlage für R0 > 1 ist in der arXiv-Fassung ein Ratensatz mit vier Startwerten (R0 ≈ 1,52, Abb. 1).
Ein geprüftes Beispiel mit mehreren Gleichgewichten widerspräche dieser Erwartung, aber keinem Theorem der Arbeit.

## 3. Was die Grenzfälle sagen

| Modell mit Lebensalter | Eindeutig bei R0 > 1? | Gleichgewicht kann instabil sein? |
|---|---|---|
| SIS (Immunität sofort weg) | ja, global stabil, keine Wellen: Busenberg, Iannelli, Thieme 1991 [A] | nein |
| SIR, trennbar | ja: laut Franceschetti u. a. 2012, S. 578 [V], mit Verweis auf eine ältere Arbeit | **ja: Thieme 1991** [A], bestätigt durch Kuniya und Inaba 2023 [V]. Durch altersabhängige Empfänglichkeit: Andreasen 1995, laut Franceschetti u. a. S. 578 [V] |
| SIR, allgemein | **nein: Franceschetti u. a. 2012**, 3 × 3 Kontakte, bis zu 3 Gleichgewichte. Bei 2 × 2 mit stückweise konstanten Kontakten immer eindeutig, nicht aber, wenn die Ansteckungsfähigkeit exponentiell mit dem Alter steigt (S. 589) [V] | ja, auch Chaos, dort numerisch [V] |
| **SIRS, trennbar** | **offen laut Okuwa u. a. 2019** | siehe unten |

Mehrdeutigkeit bei trennbaren Kontakten wäre damit eine Eigenschaft **zwischen** zwei eindeutigen Grenzfällen. Das macht sie interessant.

Zwei Folgerungen [E], plausibel, aber nicht bewiesen:
- SIR ist SIRS mit δ = 0, und δ = 0 ist in beiden Ausgangsarbeiten erlaubt. Thiemes Instabilität ist also schon ein Fall von „SIRS mit Alter“ und sollte
  bei sehr langsamem Verlust der Immunität bestehen bleiben. **Wellen bei langer Immunität wären daher kaum neu.** Neu könnten sie bei deutlichem Verlust sein.
  Für SIR beweisen Kuniya und Inaba 2023 (MBE 20(7), 13036–13060, 10.3934/mbe.2023581, Einleitung, Modell, Diskussion [V]) eine Hopf-Verzweigung, wenn nur die
  Ansteckungsfähigkeit vom Alter abhängt, und zeigen Wellen numerisch. Offen lassen sie dort altersabhängige Empfänglichkeit. Vorläufer: Kuniya 2019,
  10.1016/j.aml.2018.12.010 [S].
- Ebenso sollten die Gleichgewichte von Franceschetti u. a. bei kleinem δ bestehen bleiben. **Mehrere Gleichgewichte bei nicht trennbaren Kontakten
  wären daher kaum neu.** Das Beispiel sollte trennbar sein.

Bei Thieme ist die Empfänglichkeit unabhängig vom Alter und die Ansteckungsfähigkeit stark auf eine Altersklasse gebündelt (Referat zbMATH). Das ähnelt
unserem h. Zur Stabilität in unseren Beispielen siehe `BEWEIS.md` aus Auftrag 1, Abschnitt 8 (nur Gleitkomma).

## 4. Nächste Vorarbeit außerhalb von SIRS

**Griffin 2016, Malaria Journal 15:389, 10.1186/s12936-016-1437-9 [V, ohne Zusatzdateien].** Angepasstes Malariamodell mit Alter, erworbener Immunität,
ungleichen Stichraten und Behandlung. Für einen Teil der Parametersätze ist R0 keine monotone Funktion der Übertragungsstärke. Wörtlich:
„For R0 > 1, the bistable region consists of **two stable endemic states**“. Die Stabilität wurde numerisch geprüft.
- Das Bild ist dasselbe wie bei uns: Verzweigung nach vorn, danach ein Bereich mit zwei Niveaus. Griffin betont auch, dass man das nahe R0 = 1 nicht sieht.
- **Nach Griffin ist es für Malaria unwahrscheinlich:** Bis 80 % Behandlung ist der Verlauf mit über 99 % Wahrscheinlichkeit monoton. Im zweiten Modell
  (OpenMalaria) kam es gar nicht vor. Das ist wichtig für Auftrag 3.
- Mit den am besten passenden Werten gibt es **keine** zwei Niveaus (Abstract).
- Unterschied: Dort liegt es an mehreren Arten von Immunität samt Behandlung, nicht allein an altersabhängigen Raten. Einfaches SIRS und ein Beweis fehlen.

Weitere Arbeiten mit mehreren Zuständen, aus anderen Gründen:

| Arbeit | Lesestand | Was dort anders ist |
|---|---|---|
| Alonso, Dobson, Pascual 2019, 10.1098/rstb.2018.0275 | Vorabfassung in Teilen [V], ohne Zusatzdatei | Malaria mit Mehrfachinfektion, zwei stabile Zustände. **Kein Lebensalter**, das nennt die Diskussion nur als andere Modellart |
| Águas u. a. 2008, 10.1371/journal.pone.0001767; Keegan, Dushoff 2013, 10.1186/1471-2334-13-428 | [A], dazu Griffins Beschreibung | Infektion neben Infektionsfreiheit, bei R0 < 1 |
| Richard u. a. 2022, arXiv 2012.15147, 10.1016/j.nonrwa.2021.103393 | Abstract und Theorem 3.6 [V] | Lebensalter und Zeit seit Infektion. Mehrere Gleichgewichte für R0 < 1, durch Todesfälle. Ist die Bedingung (16) erfüllt: eindeutig |
| Scarabel, Coldwell, Cassidy 2026, 10.1016/j.mbs.2026.109671 | [A], arXiv 2511.09196 durchsucht | Zeit seit Infektion, **nicht Lebensalter**. Stabiles Gleichgewicht neben stabiler Welle |
| Reluga, Medlock, Perelson 2008, 10.1016/j.jtbi.2008.01.014 | [S] | gestufte Immunität ohne Lebensalter, mehrere stabile Zustände möglich |
| Wang, Jing, Xiang, Huo 2026, 10.1186/s13662-026-04069-0 | [S] | zweistufiger Immunitätsverlust. Laut Auszug bis zu drei Gleichgewichte und zwei stabile mit Infektion. Ob mit Alter: unklar |
| Breda, Visetti, arXiv 0806.3424, erschienen 2012 | Einleitung, Modell, Abschnitt 5 [V] | S–I mit Alter und **trennbaren** Kontakten, zwei Gleichgewichte durch Todesfälle (Theorem 5.5) |
| Okuwa, Inaba, Kuniya 2021, 10.3934/mbe.2021289 | Abstract und Diskussion [V] | Zeit seit Genesung, **nicht Lebensalter**. Lebensalter dort als Zukunftsaufgabe genannt |

## 5. Arbeiten, die „SIRS mit Alter“ und Eindeutigkeit oder Stabilität melden

Sie könnten unserem Beispiel scheinbar widersprechen und gehören bei einer Einreichung erklärt.

| Arbeit | Lesestand | Einordnung |
|---|---|---|
| Khan, Zaman 2018, Appl. Comput. Math. 17(2), 185–204 | [A] | meldet genau ein Gleichgewicht bei R0 > 1. Vergleich unter der Tabelle |
| El-Doma 2006, Appl. Appl. Math. 1(1), 36–61 | **[V], ganz** | enthält unser Modell bei stetigen Raten nach einer Umrechnung. Eindeutigkeit dort ausdrücklich **offen**, außer bei lebenslanger Immunität. Einzelheiten unter der Tabelle |
| Li, Gupur 2004, 10.3934/dcdsb.2004.4.643 | [A] | nach El-Doma (S. 39) dasselbe Modell wie seines, aber ohne Übertragung bei Geburt. Es enthält unseres dann vermutlich auch [E]. Laut Abstract: Ohne Infektion stabil unter der Schwelle, darüber **existiert** ein Gleichgewicht mit Infektion. Eindeutigkeit und dessen Stabilität nicht erwähnt |
| Lafaye, Langlais 1993, C. R. Acad. Sci. 316, 347–350 | [A] | zwei SIRS-Modelle mit Alter laufen gegen Gleichgewichte, keine Wellen. Voraussetzungen unbekannt |
| Ma, Zhang 2021, 10.3934/mbe.2021465 | Modell und Theorem 3.2 [V] | anderes Modell: Ansteckung nur innerhalb desselben Alters |
| Tudor 1985, 10.1016/0025-5564(85)90081-1 | **[V], ganz** | SIRS mit n Altersgruppen und Übergang zwischen ihnen. Eindeutigkeit und Stabilität mit Infektion nur **vermutet**, und nur bei lebenslanger Immunität. Einzelheiten unter der Tabelle |
| Cao u. a. 2022, 10.3934/era.2022194 | Modell [V] | „Age“ ist hier die Zeit seit Genesung, nicht das Lebensalter |
| Chen, Yang, Zhang 2014, 10.3934/mbe.2014.11.449 | Abstract, Theorem 4.12, Diskussion [V] | „Age“ ist die Zeit seit Infektion. Globale Stabilität nur unter Zusatzbedingung |
| Zhang, Suo 2015, J. Shanghai Univ. 21(3), 336–343 | [S] | „Age“ ist laut Auszug die Zeit seit Infektion |
| Banerjee, Götz, Panda, arXiv 2602.21150 | Modell und Aussage von Theorem 1 [V] | Dengue mit Lebensalter und Impfung, eindeutig bei R0 > 1. Genesene sind sofort wieder empfänglich, **kein Immunitätsverlust im Modell** |
| Budhwar, Daniel, Kumar 2020, Springer Proc. Math. Stat. 307, 207–219 | nur Titel | SIRS mit Alter und Mücken, mit zuwandernden Infizierten. Dem Titel nach nahe an Djaoue u. a. |
| Chen, Li, Dai 2005, J. Syst. Sci. Math. Sci. 25(4), 385–397 | [A] | MSEIR mit Alter, Impfung und Immunitätsverlust. Mindestens ein Gleichgewicht, Eindeutigkeit nicht erwähnt |
| Malaguti, Perrotta 2026, arXiv 2603.12943 | Einleitung [V] | heißt SIRS, aber wer dort immun wird, bleibt es. Existenz von Lösungen, nichts zu Gleichgewichten |
| Cai, Lei, Wang 2025, 10.1142/s0218127425500956 | nur nach Angabe des Prüfers | „age-structured“ mit Reinfektion, Verzweigung rückwärts. Welches Alter gemeint ist: ungeklärt |

Dazu fünf Arbeiten, auf die der Prüfer hinweist (Lesestand nach seiner Angabe, außer Breda und Visetti):

| Arbeit | Lesestand | Warum |
|---|---|---|
| Cha, Iannelli, Milner 1997, „Are multiple endemic equilibria possible?“, World Scientific, S. 779–788, zbMATH 1262341 | [A] | der Titel ist unsere Frage. SIR mit Alter, laut Referat „unique endemic equilibria in most cases“. Kein SIRS |
| Breda, Visetti, arXiv 0806.3424, S. 25 | [V] | „It is well known that, when the population size is fixed and transmission is inter-cohort, one has uniqueness of endemic states.“ **Wörtlich widerspricht das unserem Beispiel.** Gemeint sind wohl Modelle ohne Schutzverlust oder ganz ohne Schutz [E]. Belegt ist es dort nur mit zwei Verweisen: Busenberg, Cooke, Iannelli 1988 und Greenhalgh 1988, beide ungelesen |
| Lopez, Coutinho 2000, 10.1007/s002850050178 | [A] | Eindeutigkeit für SIR mit Alter, laut Abstract auf weitere Modelle übertragbar. Ob auf SIRS, ist offen |
| Banasiak, M'pika Massoukou 2014, 10.3934/dcdsb.2014.19.2383 | **[V]** (Nachtrag 27.12.2026) | trotz des Namens SIRS **kein Schutzverlust**, und die Infektion verschwindet. Keine Aussage zu Gleichgewichten mit Infektion. Einzelheiten in `2026-12-26_kurze-infektion-neuheit.md`, Abschnitt 2 |
| Yang, Zhou, Li 2022, 10.1016/j.aml.2022.108292 | [S] | SVIRS „age-structured“, Verzweigung rückwärts, also mehrere Gleichgewichte unter der Schwelle. Welches Alter gemeint ist: ungeklärt |

### Khan und Zaman 2018 gegen unser Beispiel

**Belegt aus dem Abstract** (Verlagsseite und zbMATH 7122380, gleicher Inhalt. Volltext nicht erreichbar):
- Das Modell heißt „new age-structured SIRS endemic model“. Bei R0 > 1 gibt es „a unique endemic equilibrium“, lokal stabil nur „under certain conditions“.
- Zur Immunität: „after a fixed period of time when infected, the individuals will again return to the susceptible class“.
- Schlagwort „recruitment rate“ (Zustrom).

**Nicht im Abstract:** ob „age“ das Lebensalter ist, welche Raten vom Alter abhängen, die Form der Kontakte und die Voraussetzungen des Eindeutigkeitssatzes.

**Vermutet [E]:**
- **Anderer Schutzverlust.** Wörtlich genommen endet die Immunität nach fester Zeit. Bei uns geht sie mit einer Rate w(a) verloren, die vom Alter abhängt. Das wäre
  ein anderes Modell, und beide Aussagen könnten nebeneinander stehen. Der Satz kann aber auch nur eine lose Umschreibung einer Rate sein.
- **Anderes Alter.** Eine Arbeit derselben Autoren aus demselben Jahr hat laut Titel „continuous age-structure in the exposed and infectious classes“
  (Optim. Control Appl. Methods 39(5), 1716–1727). Das klingt nach Zeit seit Infektion.
  **Dagegen spricht** die SIR-Arbeit von Tahir, Khan, Din, Khan und Zaman 2021 (10.3934/dcdss.2021054, Tabelle 1 und Literaturliste auf der Verlagsseite gelesen).
  Beide Autoren sind beteiligt, die SIRS-Arbeit ist dort als Nr. 18 zitiert. b(a) ist nur für 15 < a < 40 von null verschieden, das ist offenbar das Lebensalter.
  Für die SIRS-Arbeit belegt beides nichts. **Ein echter Widerspruch zu unserem Beispiel bleibt gut möglich.**
- **Engere Voraussetzungen.** Ist zum Beispiel w konstant und fällt die Empfänglichkeit nicht mit dem Alter, wäre Eindeutigkeit auch nach Satz C aus PR 261 zu erwarten.
  Konstantes g und w allein würden nicht genügen, denn dafür hat Auftrag 1 ein Beispiel mit mehreren Gleichgewichten (`BEWEIS.md`, Abschnitt 6).

**Was folgt daraus [E]?** Justus' Einwand trifft im Kern zu: Ein Satz „es gibt genau eines“ kann kein Beispiel mit mehreren enthalten. Das Gegenbeispiel ist für das
Modell von Okuwa u. a. 2019 in Lean bewiesen. Hätten Khan und Zaman dasselbe Modell und ließen sie Stufenraten zu, wäre ihre Aussage in dieser Allgemeinheit falsch.
Verlangen sie stetige Raten, trägt nur der Handbeweis (`altersstruktur-gegenbeispiel/BEWEIS.md`, Abschnitt 5, „Glatte Raten“).
Drei Einschränkungen:
- Lean belegt die Aussage über das Modell von 2019. Es sagt nichts darüber, ob Khan und Zaman dieses Modell haben. „Khan und Zaman irren“ ist also nicht belegt.
- Auch Sätze außer dem Einpendeln können berührt sein: jede Aussage „genau ein“ und jede Stabilitätsbedingung, denn beides melden sie.
- Andere, unbekannte Arbeiten können das Gegenbeispiel weiter vorwegnehmen. Der Einwand betrifft nur Khan und Zaman.

| Unser Ergebnis | Status bei uns | Kann der Abstract es vorwegnehmen? |
|---|---|---|
| Mehrere Gleichgewichte bei R0 > 1 | in Lean, mit Stufenraten | nein, er behauptet das Gegenteil |
| Zwei stabile Niveaus (PR 275) | Handbeweis | nein, aus demselben Grund. Der Widerspruch besteht ebenso, die Absicherung durch Lean fehlt hier noch |
| Genau eines bei g ≤ 2w (Satz A, Teil 1), Satz C | A in Lean, C Handbeweis, Status behauptet | **möglich**, falls ihr Modell unseres enthält und ihr Beweis unter solchen Bedingungen trägt |
| Einpendeln aller Verläufe bei g ≤ 2w (Satz A, Teil 2) | in Lean | nach dem Abstract nein: Er meldet mit Infektion nur **lokale** Stabilität „under certain conditions“ |
| Lokale Stabilität bei g ≤ 2w | Handbeweis (M(t) steigt nie, Satz A Teil 2), nicht Teil der Lean-Aussage | **möglich**, falls ihre „certain conditions“ ähnlich lauten |
| Lösbarkeit, kein Gleichgewicht mit Infektion bei R0 ≤ 1 | aus Okuwa u. a. 2019 bekannt | ja, der Abstract meldet beides, sogar globale Stabilität ohne Infektion bei R0 ≤ 1. Neu ist es bei uns ohnehin nicht |
| Viele Städte, Kontakte nach dem Alter beider (PR 277) | Handbeweis | Städte oder Gruppen nennt er nicht. Berührt wäre höchstens „genau eines“ für eine einzige Stadt |
| Zwei gleiche Städte, zwei stabile Zustände (PR 277, Beispiel 5) | Intervallrechnung | kein Hinweis |
| Lange Immunität, Stabilitätsbedingungen (PR 278, Satz 2) | Handbeweis | **offen**, denn ihre „certain conditions“ kennen wir nicht |
| Lange Immunität, instabile Beispiele, simulierte Wellen (PR 278) | Fehlerschranken, Wellen nur simuliert | kein Hinweis. „Under certain conditions“ lässt Instabilität sonst offen, der Abstract nennt aber weder sie noch Wellen |

**Fazit:** Der Volltext muss nicht mehr vorliegen, damit das Gegenbeispiel stehen bleibt. Bleibt er unerreichbar, gehört in jeden Text offen: Khan und Zaman melden
Eindeutigkeit, wir kennen nur den Abstract, das Verhältnis der Modelle ist ungeklärt. Für „genau eines“ bei g ≤ 2w ist dann keine Neuheit zu behaupten.

### El-Doma 2006: unser Modell, die Frage offen

Volltext ganz gelesen, einzelne Formeln in der Textfassung schlecht lesbar.

**Modell (S. 37–39).** Lebensalter, trennbare Kontakte k1(a)·k2(a'), Genesung γ(a), Schutzverlust δ(a), Impfung ν(a), Übertragung bei Geburt (q), abgeschwächte
Ansteckung Immuner (ε). Keine Todesfälle durch die Krankheit. Mit ν = 0, q = 0, ε = 0 bleibt fast unser Modell, mit zwei Unterschieden:
- **Alle Raten sind stetig.** Unser Lean-Beispiel hat Stufen. Dass es auch mit stetigen Raten geht, steht nur im Handbeweis (`altersstruktur-gegenbeispiel/BEWEIS.md`).
- **Kein Höchstalter.** Das Alter läuft bis unendlich, die Sterberate ist überall endlich und wächst ab einem Alter a0 streng (S. 38). Wörtlich enthält er unser
  Modell also nicht. In Anteilen kommt die Sterberate aber nur im Produkt k2·π vor. Unser Höchstalter lässt sich deshalb in k2 stecken, wenn sich die Raten über ω
  hinaus stetig fortsetzen lassen. Gleichgewichte und Verläufe in Anteilen bleiben gleich (Umrechnung des Prüfers, [E], `pruefungen/pr-282.md`, Befund 2).
- ε heißt dort „positive real number ∈ [0,1]“, ε = 0 benutzt er später selbst.

| Aussage | Bei El-Doma | Verhältnis zu uns |
|---|---|---|
| Genau eine Lösung, stetige Abhängigkeit vom Start | Theoreme 2 und 3 | bekannt, siehe Abschnitt 1, Punkt 5 |
| Mindestens ein Gleichgewicht bei Rν > 1 | Theorem 5 | bekannt |
| Eindeutigkeit bei δ = 0 und q = 0 (SIR) | ja, S. 53 | **das ist unser Satz C für w = 0**, also bekannt |
| Eindeutigkeit sonst | „may not be unique due to possible lack of monotonicity“ (S. 48), „**an open problem**“ (S. 58) | unser Gegenbeispiel und Satz A betreffen diese Frage. „Offen“ meint sein ganzes Modell mit Impfung und Übertragung bei Geburt, den Fall ohne sie nennt er nicht eigens |
| Kontinuum von Gleichgewichten | Theorem 4, nur bei q = 1 (alle Neugeborenen Infizierter infiziert) | anderer Grund, nicht unser Fall |
| Stabilität mit Infektion | Theoreme 8 bis 12, nur lokal, in Sonderfällen (ε = 1, δ = 0, genügend kleine Ansteckungskraft) | keine Bedingung wie g ≤ 2w oder b/w |

Ein Beispiel mit mehreren Gleichgewichten, zwei stabile Niveaus, Wellen oder Städte kommen nicht vor. **Satz A und B, das Gegenbeispiel und Satz C für w > 0 stehen dort nicht.**

**Achtung bei seinen Stabilitätssätzen.** Theorem 9 sagt: Bei lebenslanger Immunität ist das Gleichgewicht mit Infektion immer lokal stabil. Das verträgt sich nicht mit Thieme
1991 [A] und Kuniya und Inaba 2023 [V], die für SIR mit trennbaren Kontakten Instabilität zeigen. Beide Aussagen können nicht zugleich allgemein gelten. Der
Beweis stützt sich darauf, dass die reelle Wurzel den größten Realteil habe (S. 53). Begründet ist das nur auf S. 49 für eine andere Gleichung, über Beträge. Das
trägt, solange der Kern positiv ist, hier wird aber ein Term abgezogen. Der Prüfer bestätigt die Lücke und fand ein Beispiel mit instabilem Gleichgewicht
(Gleitkomma, `pruefungen/pr-282.md`, Abschnitt 3). El-Doma nennt Thieme 1990 und Andreasen 1995 in der Einleitung, geht auf den Widerspruch aber nicht ein. Als
Beleg gegen unsere instabilen Beispiele taugt Theorem 9 nicht. Wer sie veröffentlicht, sollte es nennen.

### Tudor 1985: Altersgruppen und eine Vermutung

Volltext ganz gelesen. **Modell:** n Altersgruppen, in jeder die Anteile S, I, R. Innerhalb einer Gruppe sind alle Raten konstant. Man wechselt mit fester Rate ρ_i in die
nächste Gruppe, also ein System gewöhnlicher Differentialgleichungen. Beliebige Kontaktmatrix λ_ij, Impfrate θ_i, Schutzverlust ε_i, keine Todesfälle durch
die Krankheit. S(A) ist der größte Realteil der Linearisierung ohne Infektion, das Vorzeichen entscheidet wie R0 über oder unter 1.

| | Inhalt | Status bei Tudor |
|---|---|---|
| S(A) < 0 | Die Infektion stirbt aus, auch mit Schutzverlust (Theoreme 3.4 und 3.7) | bewiesen |
| S(A) > 0, ε_i = 0 und γ_i > θ_i | Es gibt **mindestens ein** Gleichgewicht mit Infektion (Theorem 3.8) | bewiesen für n = 3, größere n „in similar fashion“ |
| S(A) > 0, ebenso | Es ist das einzige und zieht alles an, was nicht ganz ohne Infizierte startet (S. 143) | **Vermutung**, „based on numerous numerical calculations“ |
| Schutzverlust ε_i > 0 | Gleichgewicht mit Infektion | nichts, auch keine Vermutung |

Zum SIRS-Fall, um den es bei uns geht, sagt Tudor über das Gleichgewicht mit Infektion also nichts. Unsere Sätze stehen dort nicht.

**Ist die Vermutung bewiesen oder widerlegt?** In der Literatur habe ich für genau sein Modell weder das eine noch das andere gefunden. Nächste Arbeiten:

| Arbeit | Lesestand | Was sie zur Vermutung sagt |
|---|---|---|
| **Hethcote 2000**, SIAM Review 42, 599–653, S. 637 | [V], einschlägige Seiten | Altersgruppen wie bei Tudor, zusätzlich mit Latenzzeit: Das Gleichgewicht „could be unstable for unusual or asymmetric choices“ der Kontaktraten. Ohne Beispiel und Beweis, ohne Bezug auf Tudors Vermutung |
| Zhou, Wang, Xiao, Li 2019, 10.1016/j.mbs.2018.12.003 | [V], S. 27–30 und Schluss | dasselbe Gruppenmodell, allgemeiner. Nennen die globale Stabilität „still an open problem“. Ihr Satz braucht eine Bedingung, die bei Tudor **nie** erfüllt ist, weil dort niemand von außen in die oberen Gruppen kommt. Er sagt zu Tudors Vermutung also nichts |
| Kuniya 2018, 10.3390/math6090147 | [V], Modell, Umformung, Diskussion | entspricht Tudors Modell mit zwei Gruppen, von denen nur die zweite ansteckt. Numerisch stabil. Mit einer dritten Gruppe kippt es |
| Andreasen 1992, Tekster fra IMFUFA 233, Roskilde | [V], in Teilen | stetiges Alter, trennbare Kontakte: Instabilität und Dauerwelle durch Näherungsrechnung und Simulation, kein strenger Beweis |
| Kuniya 2011, 10.1016/j.nonrwa.2011.03.011 | [S] | macht aus dem SIR-Modell mit Alter ein System mit Altersgruppen. Global stabil unter Zusatzannahmen, die wir nicht kennen. Zitiert Tudor |
| Franceschetti u. a. 2012 | [V] | **mehrere** Gleichgewichte und Dauerwellen bei drei Altersklassen. Aber: Das Alter läuft stetig, jeder verlässt eine Klasse genau an der Altersgrenze. Bei Tudor geschieht der Wechsel zufällig mit fester Rate |
| Thieme 1991 [A], Kuniya und Inaba 2023 [V] | | genau ein Gleichgewicht, das instabil sein kann, auch bei trennbaren Kontakten. Ebenfalls stetiges Alter |

**Widerlegt ist die Hälfte zur Stabilität**, in der allgemeinen Fassung und schon bei **drei Gruppen**. Das erste Beispiel stammt vom Prüfer (`pruefungen/pr-282.md`, Befund 5: γ = 100,
nur Gruppe 3 steckt an, führendes Eigenwertpaar 0,112 ± 27,87i). Ein zweites mit lauter positiven Kontakten und Sterberaten steht in `pruefungen/tudor-1985.md` (0,098 ± 27,87i).
Status der Instabilität: **geprüft**, je zwei unabhängig geschriebene Programme, exakt oder mit Fehlerschranken (`pruefungen/pr-293.md`, Abschnitt 4). Kein Lean.
**Widerlegt ist auch die Hälfte zur Eindeutigkeit**, bei **vier Gruppen**: mindestens drei Gleichgewichte, zwei stabil, **geprüft** (`pruefungen/pr-303.md`). Höchstens eines bis drei Gruppen ist inzwischen **in Lean bewiesen und geprüft**, ebenso beide Widerlegungen mit neuen Beispielen (`verallgemeinerung/tudor-lean/AUSSAGE.md`, `pruefungen/pr-317.md`, nachgetragen am 26.12.).
Zhou u. a. 2019 nennen die Frage für Altersgruppen auf S. 28 lohnend. Neuheit ist nicht belegt.
**Offen bleibt** die Stabilität bei Tudors besonderer Kontaktform aus seinem Abschnitt IV, mit der er Masern rechnet.
**Dauerwelle:** In beiden instabilen Beispielen gibt es eine stabile periodische Lösung, **geprüft** (`pruefungen/pr-302.md`). Für stetiges Alter zeigen Kuniya 2019 und Kuniya und Inaba 2023 (10.3934/mbe.2023581) schon
periodische Lösungen nahe einem kritischen Wert. Neu wären höchstens die festen Zahlen, die Größe der Welle, ihre nachgewiesene Stabilität und der Startbereich.

**Weitere Überlegungen [E, nicht bewiesen]:**
- Tudor lässt beliebig viele Gruppen zu. Viele schmale Gruppen nähern das stetige Alter an. Die Beispiele von Franceschetti u. a. und von Thieme sprechen deshalb
  dafür, dass **beide Teile der Vermutung bei genügend vielen Gruppen falsch sind**. Der Übergang vom stetigen Modell zu Gruppen wäre zu beweisen.
  Für wenige Gruppen folgt daraus nichts, dort zählt nur die Rechnung oben.
- Wörtlich genommen braucht sie eine Zusatzannahme: Kann sich in Gruppe 1 niemand anstecken (λ_1j = 0 für alle j), ist I_1 = 0 in jedem Gleichgewicht, und ein
  inneres gibt es nicht, auch wenn S(A) > 0 ist. Das trifft auch Theorem 3.8. Gemeint ist wohl, dass die Infektion
  jede Gruppe erreicht. Als Widerlegung zählt das nicht.
- Für **trennbare** Kontakte λ_ij = b_i·a_j, so wie Tudor sie auf S. 143 selbst schätzt, ist die Eindeutigkeit kurz zu sehen: Mit J = Σ a_j N_j I_j hängt jedes S_i
  im Gleichgewicht nur von J ab und fällt mit J. Die Bedingung lautet Σ c_i S_i(J) = 1 mit festen c_i ≥ 0, das hat höchstens eine Lösung. Das ist das
  Argument aus unserem Satz C für w = 0. Über die Stabilität sagt es nichts, und in anderen Arbeiten kann es längst stehen.

**Sagen unsere Ergebnisse etwas dazu?** Keines trifft genau sein Modell:
- Satz A verlangt g ≤ 2w, bei Tudor ist w = 0. Satz C für w = 0 gilt für stetiges Alter und eine Bevölkerung mit trennbaren Kontakten. Übertragbar ist nur das Argument oben.
- Beispiel 5 (zwei gleiche Städte, lebenslange Immunität, drei Gleichgewichte) hat zwei Bevölkerungen nebeneinander. Bei Tudor gibt es nur eine Kette von Gruppen, die
  jeder durchläuft. Es widerlegt die Vermutung also nicht. Es ist auch in stetigem Alter gerechnet.
- Das Gegenbeispiel in Lean und die Wellen bei langer Immunität haben Schutzverlust, die Vermutung nicht.

**Einschätzung:** Dass Altersstruktur bei lebenslanger Immunität instabil machen kann, ist seit Thieme 1991 bekannt. Neu wären höchstens die exakten Beispiele für Tudors Gruppenmodell und der Nachweis der Welle darin.
Wer sie verwendet, nennt Hethcote 2000, Thieme 1991, Andreasen 1992, Franceschetti u. a. 2012, Kuniya 2019 und Kuniya und Inaba 2023 dazu und sagt, was offen ist.

## 6. Gibt es den positiven Satz aus Auftrag 2 schon?

Gefragt ist nach PR 261 (`pruefungen/pr-261.md`). Satz A steht inzwischen in Lean (`unique_equilibrium`, `convergence`), B und C sind Handbeweise, Status
behauptet. Hier geht es nur um Vorläufer. Vorausgesetzt sind trennbare Kontakte, endliches Höchstalter, gleichbleibende Bevölkerung und keine Todesfälle durch die Krankheit.
- **Satz A:** Bei R0 > 1 und g ≤ 2w in jedem Alter gibt es genau ein Gleichgewicht mit Infektion. Jeder Verlauf, bei dem die Infektion nicht ausstirbt, pendelt
  sich dort ein.
- **Satz B:** Die 2 ist scharf, wenn die Lebensspanne passend lang gewählt werden darf.
- **Satz C:** Fällt b/w mit dem Alter nicht (zum Beispiel w > 0 konstant, b nicht fallend), dann höchstens ein Gleichgewicht mit Infektion. Ist w = 0 in
  jedem Alter, gilt dasselbe für jedes b.

**Ergebnis: kein Vorläufer gefunden für Satz A, Satz B und Satz C bei w > 0. Satz C bei w = 0 ist bekannt.** Am nächsten kommen:

| Arbeit | Lesestand | Verhältnis zu PR 261 |
|---|---|---|
| Djaoue u. a. 2026 | [V] | eindeutig nur bei r_2 = 0 oder altersunabhängigen Raten. Keine Bedingung vom Typ g ≤ 2w oder b/w |
| Busenberg, Iannelli, Thieme 1991 | [A] | SIS mit Alter: eindeutig und global stabil. Das ist der Grenzfall w → ∞ von Satz A [E] |
| Franceschetti u. a. 2012, S. 578 | [V] | SIR, trennbar: immer eindeutig. **Das ist Satz C für w = 0.** Satz A enthält diesen Fall nicht |
| El-Doma 2006, S. 53 | [V] | ebenso: eindeutig bei δ = 0 und q = 0 |
| Breda, Visetti, arXiv 0806.3424, Theorem 5.3, Bemerkung 5.4 | [V] | **ähnlichste Bedingung zu Satz C:** S–I mit Todesfällen ist eindeutig, wenn die Empfänglichkeit K und das Verhältnis h = q/r (mit q Ansteckungsfähigkeit, r Gewicht des Alters in der Bevölkerungsgröße) mit dem Alter nicht fallen. Anderes Modell, kein Schutzverlust, anderer Beweis (Ungleichung von Hadeler und Dietz) |
| Cha, Iannelli, Milner 1998, 10.1016/s0025-5564(98)10006-8, SIR | [A] | „Uniqueness is shown in each case“, Bedingungen im Abstract nicht genannt |
| Cha, Dissertation Purdue, SIR, trennbar, mit Übertragung bei Geburt | [S] | laut Auszug eindeutig, wenn die **Genesungsrate mit dem Alter nicht fällt**. Monotonie als Bedingung, aber an eine andere Rate als in Satz C |
| Inaba 1990, J. Math. Biol. 28, 411–434, SIR, allgemeine Kontakte | nach Franceschetti u. a., S. 580 [V] | eindeutig unter (H4): β(a, s) n(s) − γ φ(a, s) ≥ 0. **Begrenzt die Genesungsrate nach oben**, aber gegen die Übertragung, nicht gegen den Schutzverlust wie in Satz A |
| Gatti, Como, arXiv 2604.21065 | Einleitung, Modell, Aussagen zu Gleichgewichten [V] | SIRS mit **festen Gruppen ohne Altern**: bei R0 > 1 genau ein Gleichgewicht, bei beliebigen positiven Raten je Gruppe, **wenn die Gruppen alle direkt oder über andere zusammenhängen** (Kontaktmatrix irreduzibel). Stabilität im Allgemeinen nur lokal |

**Was das heißt [E]:**
- In festen, zusammenhängenden Gruppen mit konstanten Raten gibt es bei R0 > 1 genau ein Gleichgewicht mit Infektion (Gatti und Como). **In dieser Modellklasse ist der
  Wechsel der Altersgruppe daher nötig**, damit mehrere entstehen können. Dass er genügt, folgt daraus nicht, das müssen Beispiele zeigen.
- Der Gedanke ist nicht neu: Für SIR schreiben Franceschetti u. a. 2012, S. 590 [V], dass Muster entstehen können, „that are impossible when states are static“.
- Ohne den Zusammenhang ist die Aussage falsch: Zwei getrennte Teile haben drei Gleichgewichte (nur Teil 1, nur Teil 2, beide). So ist das Beispiel von Franceschetti
  u. a. gebaut (S. 589 [V]). In anderen Modellen entsteht Mehrdeutigkeit auch anders, etwa durch Todesfälle oder mehrere Arten von Immunität.
- Gatti und Como haben keine Geburten und Todesfälle. Mit gleich vielen Geburten wie Todesfällen je Gruppe bleibt es bei einem Gleichgewicht, denn der Anteil der
  Infizierten wächst mit dem Ansteckungsdruck, aber weniger als proportional (Überlegung des Prüfers, von mir nachvollzogen).
- Dass eine nicht fallende Empfänglichkeit Eindeutigkeit bringt, ist als **Idee** nicht neu (Breda und Visetti). Neu sein könnte die Fassung für SIRS mit b/w.
- Der Beweisweg zu Satz A (Abstände im Logarithmus, die sich nicht vergrößern) ist eine bekannte Art von Argument, siehe Zhao, „Dynamical Systems in Population
  Biology“, 2017 (nur über zbMATH gesehen). Auf SIRS mit Lebensalter angewandt habe ich ihn nicht gefunden. Nicht als neue Methode bezeichnen.
- Die 2 in „d ≤ μ + 2δ“ (Vargas-De-León 2011, aus zweiter Hand, `2026-12-22_volltexte-li-tang.md`) betrifft Todesfälle, nicht die Genesung. Kein Vorläufer.
- El-Doma und Tudor enthalten Satz A nicht, von Satz C steht bei El-Doma der Fall w = 0, beide sind ganz gelesen. Khan und Zaman, Li und Gupur
  sowie Lafaye und Langlais (Abschnitt 5) könnten Satz A teilweise enthalten. Khan und Zaman melden Eindeutigkeit, Lafaye und Langlais das Einpendeln, Li und Gupur laut Abstract keines von beiden.
  **Solange sie ungelesen sind, bleibt die Neuheit offen.**

## 7. Volltexte, die fehlen

Nach Wichtigkeit. Gelesen sind inzwischen El-Doma 2006 und Tudor 1985. Nummern 1 bis 3 könnten bei den positiven Sätzen noch etwas vorwegnehmen.

1. Khan, Zaman 2018: <http://acmij.az/view.php?id=475&lang=az&menu=journal> (nur Abstract. Kein freier Volltext gefunden, auch nicht von ChatGPT, nur ein bezahlter)
2. Li, Gupur 2004: <https://www.aimsciences.org/article/doi/10.3934/dcdsb.2004.4.643> (der PDF-Link der Seite führt auf Fehler 404)
3. Lafaye, Langlais 1993: kein Link gefunden. Inabas Buch von 2017 (10.1007/978-981-10-0188-8) ist ebenfalls ungelesen.
4. Thieme 1991: <https://link.springer.com/chapter/10.1007/978-3-642-45692-3_10> (wichtig für alles zu Wellen)
5. Kuniya 2011: <https://doi.org/10.1016/j.nonrwa.2011.03.011> (nur für Tudors Vermutung)
6. Wang u. a. 2026: <https://link.springer.com/article/10.1186/s13662-026-04069-0> (frei, Server antwortet mit Fehler 503)
7. Cha, Iannelli, Milner 1998 und 1997 („Are multiple endemic equilibria possible?“), SIR: kein freier Volltext gefunden
8. Budhwar, Daniel, Kumar 2020: Springer Proc. Math. Stat. 307, 207–219, kein freier Volltext gefunden

Was unerreichbar bleibt, wird in einem Eintrag offen als ungelesen genannt (Vorgabe von Justus).

## 8. Wie gesucht wurde

- **Zitierende Arbeiten** in Semantic Scholar, nach Titel durchgesehen: Okuwa u. a. 2019 (26), Okuwa u. a. 2021 (10), Franceschetti u. a. 2012 (23),
  Thieme 1991, Tudor 1985, Cha u. a. 1998, Busenberg u. a. 1991. Kein Titel verspricht eine Antwort. Die Liste ist unvollständig: Bei Okuwa u. a. 2019
  fehlt Djaoue u. a. selbst.
- **zbMATH** nach Titel und Abstract: 21 Treffer für „SIRS“ mit „age“ im Titel, dazu Suchen nach mehreren Gleichgewichten, Bistabilität und Nichteindeutigkeit.
- **arXiv, alphaXiv, PubMed, Websuche** mit wechselnden Begriffen.
- **Zum positiven Satz** zusätzlich: Bedingungen wie „γ ≤ 2δ“ oder „doppelt“, mit dem Alter steigende Empfänglichkeit, SIRS mit Kontraktion, subhomogenen
  Abbildungen, Thompson- und Hilbert-Metrik (Websuche, zbMATH, alphaXiv, Semantic Scholar). In Gruppenmodellen fand sich nur eine Bedingung mit Todesrate
  statt Genesungsrate (10.1007/s12190-026-02864-2 [S]).
- **Zu Tudors Vermutung:** zitierende Arbeiten zu Tudor 1985 in Semantic Scholar (rund 60) und zbMATH (29), zu Zhou u. a. 2019 und Kuniya 2011 in Semantic Scholar, nach
  Titel. Dazu Websuchen nach Altersgruppen mit Beweis, Gegenbeispiel, Instabilität und mehreren Gleichgewichten. Keine Arbeit nennt im Titel oder Auszug Tudors Vermutung.
- Bei mir hat kein Sicherheitsfilter eine Suche gestoppt. **Beim Prüfer wurde eine Websuche gestoppt** (Keuchhusten, Altersstruktur, nachlassende Immunität, zwei
  stabile Niveaus) und nicht umformuliert. Angepasste Modelle zu einzelnen Krankheiten sind daher schlecht abgedeckt.
- Lücken: Google Scholar, MathSciNet und chinesischsprachige Zeitschriften nicht durchsucht. Eine Aussage in einem Nebensatz oder Anhang findet diese Suche nicht.

## 9. Vorschlag für einen Text, falls es je eine Einreichung gibt

> Whether the endemic steady state is unique was named an open problem by El-Doma (2006), in a more general age-structured SIRS model with vaccination and
> vertical transmission, and by Okuwa, Inaba and Kuniya (2019), even under separable mixing. For the latter model we give parameters for which it is not. The
> abstract of Khan and Zaman (2018) reports a unique endemic equilibrium for an age-structured SIRS model whenever R0 > 1. We could not obtain the full text and
> do not know how their model and assumptions relate to ours. Multiple endemic states were known for the age-structured SIR model with non-separable contacts
> (Franceschetti, Pugliese and Breda 2012) and, below threshold, for an age-structured S–I model with separable contacts and disease-induced mortality (Breda and
> Visetti 2012). Two stable endemic states above threshold were reported numerically for an age-structured malaria model with acquired immunity, for some
> parameter sets but not the best-fitting ones (Griffin 2016).

Nur verwendbar, wenn das Beispiel geprüft ist und die Annahmen 3.3 und 3.8 erfüllt. Der Satz zu Khan und Zaman
entfällt oder ändert sich, sobald der Volltext gelesen ist. Vorher die Suche wiederholen.
