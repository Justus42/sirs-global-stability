# Neuheit: mehrere Gleichgewichte oder Wellen bei SIRS mit Altersstruktur

Stand 25.12.2026, Auftrag 4 der Altersrunde. Verfasst von einer KI-Sitzung. Eine andere Sitzung
hat den Stand `bc54d45` gegengelesen (`pruefungen/pr-260.md`), ihre Befunde sind hier eingearbeitet. Von keinem Mathematiker geprüft.
[V] = Volltext der einschlägigen Abschnitte gelesen, [A] = nur Abstract oder Referat, [S] = nur Suchauszug, [E] = eigene Überlegung, ungeprüft.

## 1. Ergebnis

1. **Die Frage war 2019 offen, ausdrücklich auch bei trennbaren Kontakten** (Okuwa, Inaba, Kuniya, Abschnitt 8 [V]). Djaoue u. a. schreiben
   2026, Okuwa u. a. hätten sie offen gelassen (S. 3 [V]), und nennen den allgemeinen Fall im eigenen Modell „hard to investigate“ (Abschnitt 3.5 [V]).
   **Ein Beispiel mit mehreren Gleichgewichten habe ich nicht gefunden.**
   **Eine Arbeit behauptet dem Wortlaut nach das Gegenteil unseres Beispiels:** Khan und Zaman 2018 melden für ein „age-structured SIRS endemic model“ genau
   ein Gleichgewicht mit Infektion bei R0 > 1 [A]. Ob ihr Modell unseres enthält, ist ungeklärt (Abschnitt 5).
2. **Belegt ist die Neuheit nicht.** Vier Arbeiten zu SIRS mit Alter, die sie berühren könnten, waren nicht im Volltext erreichbar (Abschnitt 7).
3. **Beim Gegenbeispiel könnte nur eine enge Aussage neu sein:** mehrere Gleichgewichte mit Infektion bei R0 > 1 im einfachen SIRS-Modell mit Lebensalter **und trennbaren
   Kontakten, ohne Todesfälle durch die Krankheit**. Fünf breitere Aussagen sind nicht neu:
   - Mehrere Gleichgewichte bei Altersstruktur und allgemeinen Kontakten: Franceschetti u. a. 2012, SIR [V].
   - Mehrere Gleichgewichte bei Altersstruktur und **trennbaren** Kontakten: Breda und Visetti, S–I mit Todesfällen durch die Krankheit [V].
     Das Beispiel hat zwei Gleichgewichte mit Infektion. R0 liegt dort knapp unter 1, nach Rechnung des Prüfers bei 0,996 (Gleitkomma).
   - Instabilität bei Altersstruktur und trennbaren Kontakten: Thieme 1991, SIR [A].
   - Wellen dabei: Kuniya und Inaba 2023, SIR, mit bewiesener Hopf-Verzweigung [V].
   - Zwei stabile Niveaus **mit Infektion bei R0 > 1 in einem Malariamodell mit Alter**: Griffin 2016 [V], siehe Abschnitt 4.
4. **Zum positiven Satz aus Auftrag 2 (PR 261) habe ich keinen Vorläufer gefunden**, weder für g ≤ 2w noch für nicht fallendes b/w bei SIRS.
   Verwandte Bedingungen gibt es bei SIR und S–I. Auch das ist kein Beleg für Neuheit, siehe Abschnitt 6.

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
| El-Doma 2006, Appl. Appl. Math. 1(1), 36–61 | [A] | SIRS mit Lebensalter, Impfung, Übertragung bei Geburt. „Bestimmt die Gleichgewichte“, Zahl **ungeklärt** |
| Li, Gupur 2004, 10.3934/dcdsb.2004.4.643 | [A] | mit Impfung. Laut Abstract globale Stabilität nur ohne Infektion. Eindeutigkeit mit Infektion nicht erwähnt |
| Lafaye, Langlais 1993, C. R. Acad. Sci. 316, 347–350 | [A] | zwei SIRS-Modelle mit Alter laufen gegen Gleichgewichte, keine Wellen. Voraussetzungen unbekannt |
| Ma, Zhang 2021, 10.3934/mbe.2021465 | Modell und Theorem 3.2 [V] | anderes Modell: Ansteckung nur innerhalb desselben Alters |
| Tudor 1985, 10.1016/0025-5564(85)90081-1 | [A] | das erste SIRS-Modell dieser Art laut Okuwa u. a. Altersgruppen, Stabilitätsanalyse. Zahl der Gleichgewichte unbekannt |
| Cao u. a. 2022, 10.3934/era.2022194 | Modell [V] | „Age“ ist hier die Zeit seit Genesung, nicht das Lebensalter |
| Chen, Yang, Zhang 2014, 10.3934/mbe.2014.11.449 | Abstract, Theorem 4.12, Diskussion [V] | „Age“ ist die Zeit seit Infektion. Globale Stabilität nur unter Zusatzbedingung |
| Zhang, Suo 2015, J. Shanghai Univ. 21(3), 336–343 | [S] | „Age“ ist laut Auszug die Zeit seit Infektion |
| Banerjee, Götz, Panda, arXiv 2602.21150 | Modell und Aussage von Theorem 1 [V] | Dengue mit Lebensalter und Impfung, eindeutig bei R0 > 1. Genesene sind sofort wieder empfänglich, **kein Immunitätsverlust im Modell** |
| Budhwar, Daniel, Kumar 2020, Springer Proc. Math. Stat. 307, 207–219 | nur Titel | SIRS mit Alter und Mücken, mit zuwandernden Infizierten. Dem Titel nach nahe an Djaoue u. a. |
| Chen, Li, Dai 2005, J. Syst. Sci. Math. Sci. 25(4), 385–397 | [A] | MSEIR mit Alter, Impfung und Immunitätsverlust. Mindestens ein Gleichgewicht, Eindeutigkeit nicht erwähnt |
| Malaguti, Perrotta 2026, arXiv 2603.12943 | Einleitung [V] | heißt SIRS, aber wer dort immun wird, bleibt es. Existenz von Lösungen, nichts zu Gleichgewichten |
| Cai, Lei, Wang 2025, 10.1142/s0218127425500956 | nur nach Angabe des Prüfers | „age-structured“ mit Reinfektion, Verzweigung rückwärts. Welches Alter gemeint ist: ungeklärt |

### Khan und Zaman 2018 gegen unser Beispiel

**Belegt aus dem Referat** (zbMATH 7122380, Volltext nicht erreichbar):
- Das Modell heißt „new age-structured SIRS endemic model“. Bei R0 > 1 gibt es „a unique endemic equilibrium“, lokal stabil nur „under certain conditions“.
- Zur Immunität: „after a fixed period of time when infected, the individuals will again return to the susceptible class“.
- Schlagwort „recruitment rate“ (Zustrom).

**Nicht im Referat:** ob „age“ das Lebensalter ist, welche Raten vom Alter abhängen, die Form der Kontakte und die Voraussetzungen des Eindeutigkeitssatzes.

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

**Fazit:** Ein Unterschied ist angedeutet (feste Dauer der Immunität), aber nicht belegt. Hätten Khan und Zaman genau unser Modell mit beliebigen altersabhängigen Raten,
widersprächen sich die beiden Aussagen, und eine wäre falsch. Das klärt nur der Volltext. **Vor einer Einreichung muss er gelesen sein.**

## 6. Gibt es den positiven Satz aus Auftrag 2 schon?

Gefragt ist nach PR 261 (Handbeweis, von einer anderen KI-Sitzung geprüft, `pruefungen/pr-261.md`, kein Lean; hier geht es nur um Vorläufer). Vorausgesetzt sind
trennbare Kontakte, endliches Höchstalter, gleichbleibende Bevölkerung und keine Todesfälle durch die Krankheit.
- **Satz A:** Bei R0 > 1 und g ≤ 2w in jedem Alter gibt es genau ein Gleichgewicht mit Infektion. Jeder Verlauf, bei dem die Infektion nicht ausstirbt, pendelt
  sich dort ein.
- **Satz B:** Die 2 ist scharf, wenn die Lebensspanne passend lang gewählt werden darf.
- **Satz C:** Fällt b/w mit dem Alter nicht (zum Beispiel w > 0 konstant, b nicht fallend), dann höchstens ein Gleichgewicht mit Infektion.

**Ergebnis: kein Vorläufer gefunden, für keinen der drei Sätze.** Am nächsten kommen:

| Arbeit | Lesestand | Verhältnis zu PR 261 |
|---|---|---|
| Djaoue u. a. 2026 | [V] | eindeutig nur bei r_2 = 0 oder altersunabhängigen Raten. Keine Bedingung vom Typ g ≤ 2w oder b/w |
| Busenberg, Iannelli, Thieme 1991 | [A] | SIS mit Alter: eindeutig und global stabil. Das ist der Grenzfall w → ∞ von Satz A [E] |
| Franceschetti u. a. 2012, S. 578 | [V] | SIR, trennbar: immer eindeutig. Grenzfall w = 0, den A und C nicht enthalten |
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
- El-Doma, Khan und Zaman, Li und Gupur sowie Lafaye und Langlais (Abschnitt 5) könnten Satz A teilweise enthalten. Khan und Zaman melden Eindeutigkeit, Lafaye
  und Langlais das Einpendeln. **Solange sie ungelesen sind, bleibt die Neuheit offen.**

## 7. Volltexte, die fehlen

Nach Wichtigkeit. Die ersten vier könnten die Neuheit noch kippen, am ehesten Khan und Zaman.

1. Khan, Zaman 2018: <https://acmij.az/view.php?id=475&lang=az&menu=journal> (Server antwortet nicht richtig, Fehler 503)
2. El-Doma 2006: <https://digitalcommons.pvamu.edu/aam/vol1/iss1/4/> (frei, die Seite verlangt aber eine Prüfung im Browser)
3. Li, Gupur 2004: <https://www.aimsciences.org/article/doi/10.3934/dcdsb.2004.4.643> (der PDF-Link der Seite führt auf Fehler 404)
4. Tudor 1985: <https://doi.org/10.1016/0025-5564(85)90081-1> (SIRS mit Übergang zwischen Altersgruppen, also unsere Modellklasse)
5. Thieme 1991: <https://link.springer.com/chapter/10.1007/978-3-642-45692-3_10> (wichtig für alles zu Wellen)
6. Wang u. a. 2026: <https://link.springer.com/article/10.1186/s13662-026-04069-0> (frei, Server antwortet mit Fehler 503)
7. Cha, Iannelli, Milner 1998, SIR (nur für Abschnitt 6): kein freier Volltext gefunden
8. Budhwar, Daniel, Kumar 2020: Springer Proc. Math. Stat. 307, 207–219, kein freier Volltext gefunden
9. Lafaye, Langlais 1993: kein Link gefunden. Inabas Buch von 2017 (10.1007/978-981-10-0188-8) ist ebenfalls ungelesen.

## 8. Wie gesucht wurde

- **Zitierende Arbeiten** in Semantic Scholar, nach Titel durchgesehen: Okuwa u. a. 2019 (26), Okuwa u. a. 2021 (10), Franceschetti u. a. 2012 (23),
  Thieme 1991, Tudor 1985, Cha u. a. 1998, Busenberg u. a. 1991. Kein Titel verspricht eine Antwort. Die Liste ist unvollständig: Bei Okuwa u. a. 2019
  fehlt Djaoue u. a. selbst.
- **zbMATH** nach Titel und Abstract: 21 Treffer für „SIRS“ mit „age“ im Titel, dazu Suchen nach mehreren Gleichgewichten, Bistabilität und Nichteindeutigkeit.
- **arXiv, alphaXiv, PubMed, Websuche** mit wechselnden Begriffen.
- **Zum positiven Satz** zusätzlich: Bedingungen wie „γ ≤ 2δ“ oder „doppelt“, mit dem Alter steigende Empfänglichkeit, SIRS mit Kontraktion, subhomogenen
  Abbildungen, Thompson- und Hilbert-Metrik (Websuche, zbMATH, alphaXiv, Semantic Scholar). In Gruppenmodellen fand sich nur eine Bedingung mit Todesrate
  statt Genesungsrate (10.1007/s12190-026-02864-2 [S]).
- Bei mir hat kein Sicherheitsfilter eine Suche gestoppt. **Beim Prüfer wurde eine Websuche gestoppt** (Keuchhusten, Altersstruktur, nachlassende Immunität, zwei
  stabile Niveaus) und nicht umformuliert. Angepasste Modelle zu einzelnen Krankheiten sind daher schlecht abgedeckt.
- Lücken: Google Scholar, MathSciNet und chinesischsprachige Zeitschriften nicht durchsucht. Eine Aussage in einem Nebensatz oder Anhang findet diese Suche nicht.

## 9. Vorschlag für einen Text, falls es je eine Einreichung gibt

> Okuwa, Inaba and Kuniya (2019) left open whether the endemic steady state of the age-structured SIRS model is unique, even under separable mixing. We give
> parameters for which it is not. Multiple endemic states were known for the age-structured SIR model with non-separable contacts (Franceschetti, Pugliese and Breda
> 2012) and, below threshold, for an age-structured S–I model with separable contacts and disease-induced mortality (Breda and Visetti 2012). Two stable endemic
> states above threshold were reported numerically for an age-structured malaria model with acquired immunity, for some parameter sets but not the best-fitting
> ones (Griffin 2016).

Nur verwendbar, wenn das Beispiel geprüft ist und die Annahmen 3.3 und 3.8 erfüllt. Vorher Nummern 1 bis 4 aus Abschnitt 7 lesen und die Suche wiederholen.
