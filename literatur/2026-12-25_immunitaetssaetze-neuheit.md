# Sind die zwei neuen Immunitätssätze in Lean neu?

Stand 25.12.2026, abends, Claude Opus 5.6 (KI). **Kein Prüfurteil.** „Nicht gefunden“ heißt nicht „neu“.
Eine andere Sitzung hat die erste Fassung gegengelesen (`pruefungen/pr-263.md`, Pull Request 265). Ihre Befunde sind hier eingearbeitet, Angaben nur von ihr tragen das Zeichen **[P]**.

**Gegenstand**

- **Satz A**, zwei Immunstufen mit Geburten im Städtenetz: `SIRS.ImmuneBirths.thresholdTheorem`, Klartext `verallgemeinerung/immunstufen-geburten-lean/BEWEIS.md`.
- **Satz B**, Schutz in zwei Zuständen, der später nachlässt: `SIRS.LateWaning.thresholdTheorem`, Klartext `verallgemeinerung/schutzkurven-spaet-lean/BEWEIS.md`.

Leseart: **[V]** Volltext, **[T]** Volltext in Teilen, **[A]** nur Abstract oder Suchauszug, **[Z]** nur über andere Arbeiten, **[E]** eigene Folgerung, von niemandem außerhalb geprüft. **[P]** nur vom Prüfer gelesen oder gezeigt.

## 1. Antwort

| | Satz A (mit Geburten) | Satz B (direkter Verlust möglich) |
|---|---|---|
| **Eine Stadt** | **bekannt**, seit 1999 und unabhängig davon als Quarantäne-Modell | **im Kern bekannt**: globale Stabilität bei R0 > 1 folgt aus dem Kriterium von Stech und Williams 1981 ([Z], [E]) |
| **Netz mit besonderer Kopplung** (Gruppen nach Zahl der Kontakte) | **ein Teil bekannt**, unter Bedingungen, die wir nicht kennen (Huang u. a. 2017, nur [A]) | bei gleichen Raten in allen Gruppen **2022 veröffentlicht behauptet** (Fu und Wang, der Beweis überzeugt uns nicht), **vielleicht 2018 bewiesen**, falls das Modell dort wie zitiert lautet und den Fall ohne Impfung einschließt (Wei u. a. 2018, nur [A] und [Z]) |
| **Beliebiges Netz, Raten je Stadt verschieden** | **nichts gefunden** | **nichts gefunden** |
| **Beweis in Lean von anderen** | **nichts gefunden** | **nichts gefunden** |

**Neu gegenüber unseren bisherigen Notizen:** Unter dem Namen **SIQRS** gibt es eine Reihe von Arbeiten, die unsere früheren Suchen nicht erfasst haben. Q steht für Quarantäne. Wer in Quarantäne ist, steckt niemanden an und kann nicht angesteckt werden. Mathematisch ist Q deshalb eine erste Immunstufe und R die zweite. Der Satz „Netz: nichts gefunden“ in `2026-12-22_kernergebnisse.md`, Abschnitte 1 und 2.2, ist damit zu weit. Er gilt nach heutigem Stand nur für allgemeine Netze, nicht für die besondere Kopplung.

## 2. Empfehlung zum Palomar-Eintrag

**Jetzt kein eigener Eintrag.** Drei Gründe:

1. **Der Zuwachs ist klein.** Zwei Immunstufen im beliebigen Netz ohne Geburten stehen schon im registrierten Eintrag PALOMAR-2026-12-24-000328 (dort „Stages“, Punkt 3). Satz A fügt Geburten hinzu, Satz B den direkten Verlust aus dem ersten Zustand.
2. **Bei besonderer Kopplung ist Satz B schon behauptet** (Fu und Wang 2022), und zwei nahe Arbeiten sind ungelesen (Wei u. a. 2018, Huang u. a. 2017). Ohne sie lässt sich nicht genau sagen, welcher Teil bewiesen ist.
3. Für eine Stadt sind beide Sätze im Kern bekannt.

Entscheidet Justus sich später dafür, dann besser **ein** gemeinsamer Eintrag für beide Sätze, ausdrücklich als Erweiterung von Punkt 3 des ersten Eintrags. Tragfähig wäre dann nur diese Aussage: beliebige unzerlegbare Netze, alle Raten je Stadt verschieden, keine Bedingung an die Raten, Beweis in Lean. Nicht tragfähig sind „neu“, „erstmals“ und jede Neuheit für eine Stadt oder für zwei Immunstufen an sich.

Möglicher Wortlaut, nur als Vorschlag für den Neuheitssatz:

> Novelty is unknown. For one population the results are essentially known (Stech and Williams 1981; Thieme and van den Driessche 1999), also under the name SIQRS, where quarantine plays the role of the first immune stage. For networks grouped by number of contacts, Fu and Wang (2022) state global stability for R0 > 1 for a model that contains the model of our second theorem, with this coupling and equal rates in all groups, as a special case. Huang, Chen and Chen (2017) and Wei, Xu and Zhou (2018) treat related SIQRS models, of which we have seen only abstracts and citations. In a limited search we found no such theorem for general irreducible networks with rates that differ between cities.

Die Zweifel am Beweis von Fu und Wang gehören nicht in einen Text nach außen, solange sie niemand außerhalb geprüft hat.

## 3. Warum die Quarantäne-Modelle zählen

**Das Modell.** Infizierte kommen mit Anteil p in Quarantäne (Q) und genesen mit Anteil 1 − p direkt (R). Aus Q geht es mit Rate η nach R, aus R mit Rate δ nach S. γ ist die gesamte Rate, mit der jemand aufhört, ansteckend zu sein.

```
Q' = pγ I − (η + μ) Q        R' = (1−p)γ I + η Q − (δ + μ) R
```

**p = 1** (alle über Q) mit Geburten ist genau Satz A mit z₁ = Q, z₂ = R, δ₁ = η, δ₂ = δ [E].

**Voraussetzungen**, sonst passt die Gleichsetzung nicht:

- In Quarantäne steckt niemand an und wird niemand angesteckt. Die Kontakte der übrigen ändern sich dadurch nicht.
- Keine Impfung S → R, keine Quarantäne für Gesunde, keine Rückkehr aus I oder Q direkt nach S.
- Keine Todesfälle durch die Krankheit. Alle sterben gleich schnell, Geburten gleichen das aus, Neugeborene sind empfänglich.
- Feste Raten in jeder Stadt, 0 < p ≤ 1. γ, η und δ sind positiv, nur bei Satz A mit Geburten darf δ = 0 sein.

**0 < p < 1** ohne Geburten (μ = 0) hat dieselbe Schutzkurve wie Satz B mit [E], nachgerechnet [P]

```
δ₁ = pδ,   ε = (1−p)δ,   δ₂ = η
Q = p z₁ + ((δ−η)/δ) z₂,   R = (1−p) z₁ + (η/δ) z₂,   Q + R = z₁ + z₂
```

Der Zufluss nach S stimmt überein: δR = ε z₁ + δ₂ z₂. Die Gleichungen für Q und R folgen aus denen für z₁ und z₂. Ich habe das mit 2000 zufälligen Sätzen von Brüchen exakt nachgerechnet, nicht in Lean.
Umgekehrt gehört in diesen Formeln zu jeder Wahl der Raten in Satz B mit ε > 0 genau ein p, nämlich p = δ₁/(δ₁+ε). Für η > (1−p)δ gibt es eine zweite, einfachere Umrechnung [P]: Q = p z₁, R = (1−p) z₁ + z₂ mit δ₁ = η − (1−p)δ, ε = (1−p)δ, δ₂ = δ.
Die Umrechnung geschieht in jeder Stadt für sich und lässt x, y und W unverändert. Sie gilt also in jedem Netz, auch mit verschiedenen Raten je Stadt.

**Sonderfall η = (1−p)δ, also ε = δ₂:** Die Umrechnung ist dann nicht umkehrbar, ihre Determinante (η − (1−p)δ)/δ ist null. Nur Starts mit Q : R = p : (1−p) gehören zu einem Start in Satz B. Die Abweichung davon, (1−p)Q − pR, klingt mit Rate δ ab.

**Grenze der Umrechnung:** Ein Start mit Q, R ≥ 0 kann auf z₁ < 0 oder z₂ < 0 führen und umgekehrt. Starts ohne Immune und ohne Quarantäne (Q = R = 0) passen immer. Für die übrigen Starts skizziert der Prüfer außerhalb des Sonderfalls ein Argument von Hand (`pruefungen/pr-263.md`, Abschnitt 3): Nach endlicher Zeit sind z₁ und z₂ positiv. Das ist nur behauptet und nicht in Lean.

**Die Gleichsetzung ist nicht neu:** Thieme und van den Driessche 1999 nennen die erste Stufe auf S. 11 und 12 der Autorenfassung selbst als mögliche Quarantäne [P].

**Mit Geburten und p < 1** entsteht Satz B mit Geburten. Den haben wir nicht bewiesen, er steckt weder in A noch in B.

**Das Netz dort ist ein Sonderfall.** Die Gruppen sind Menschen mit gleich vielen Kontakten k. Es gilt W_kj = β·k·j·P(j)/⟨k⟩, also ein Produkt aus einem Faktor für k und einem für j (Rang 1). In den Arbeiten, deren Gleichungen wir kennen, haben alle Gruppen dieselben Raten. Für Huang u. a. 2017 ist das nicht belegt. Diese Kopplung ist unzerlegbar und in unseren Sätzen enthalten [E]. Ein allgemeines Städtenetz ist nicht von dieser Form.

## 4. Die nächsten Arbeiten

| Arbeit | Was sie zeigt | Verhältnis | Leseart |
|---|---|---|---|
| Thieme, van den Driessche 1999, [doi](https://doi.org/10.1090/fic/021/38) | Eine Stadt, zwei Stufen, Geburten, Tod in jeder Stufe | enthält Satz A für eine Stadt mit μ > 0 | [V] in einer früheren Sitzung, heute nicht erneut |
| Stech, Williams 1981, [doi](https://doi.org/10.1007/BF00275827) | Eine Stadt ohne Geburten, Kriterium an die Schutzkurve | trifft auf Satz B immer zu, siehe `schutzkurven-spaet/SATZ.md`, Folgerung 2a | [Z] |
| Zhou, Jiang, Dai, Hayat 2021, [doi](https://doi.org/10.1007/s11071-020-06151-y) (über PubMed Central) | Eine Stadt, SIQRS mit Geburten, Todesfällen und direkter Genesung. Für das Modell ohne Zufall steht dort: R0 ≤ 1 stirbt aus, R0 > 1 global stabil | Fast Satz A für eine Stadt, dazu Satz B **mit** Geburten. Alle Raten sind dort positiv, die Grenzfälle p = 1 und „keine Todesfälle“ sind also streng genommen nicht erfasst. Kein Beweis an dieser Stelle, für die Schwelle R0 verweist die Arbeit auf Ma und Zhou | [T] |
| Hening u. a. 2024, [arXiv 2406.01718](https://arxiv.org/abs/2406.01718) | Nennt dieses Verhalten für eine Stadt „well known“ und stützt sich dabei auf Zhou u. a. 2021 | keine unabhängige Quelle. Nur der Weg I → Q → R, also näher an Satz A | [T] |
| **Li, Wang, Guan 2014**, [doi](https://doi.org/10.1016/j.cnsns.2013.07.010) | Netz nach Kontaktzahl, SIQRS, nach Zhang u. a. 2021 **ohne Geburten, mit Impfung α**, Gleichungen unter der Tabelle. Aussterben, Fortbestehen der Infektion | Vorläufer. Nur mit α = 0 ist das Modell Satz B bei besonderer Kopplung | [A], Gleichungen [Z] |
| **Huang, Chen, Chen 2017**, [doi](https://doi.org/10.1016/j.cnsns.2016.07.014) | Netz nach Kontaktzahl, SIQRS mit Geburten, Sterben und Impfung. Bei R0 > 1 läuft alles ins Gleichgewicht, aber nur unter Bedingungen, das bestätigt die Arbeit in Entropy 2023 | am nächsten an Satz A, enthält ihn aber nur ohne Impfung und nur zum Teil | [A], [Z] |
| **Wei, Xu, Zhou 2018**, [doi](https://doi.org/10.1016/j.physa.2018.08.119) | Modell von Li u. a. 2014. Gleichgewicht mit Infektion global stabil, der Abstract nennt keine Bedingung. | Geben Zhang u. a. das Modell richtig wieder, dann gilt: Satz B bei besonderer Kopplung und gleichen Raten ist enthalten, falls Wei den Fall α = 0 einschließt. Das ist offen. Satz A mit Geburten wäre nicht enthalten | [A], [Z] |
| **Fu, Wang 2022**, [doi](https://doi.org/10.1016/j.chaos.2022.112562) (PubMed Central) | Netz nach Kontaktzahl, keine Geburten, I → Quarantäne und I → R, dazu Impfung δ und Quarantäne für Gesunde q_S. Theorem 3.3: bei R0 > 1 global stabil, ohne weitere Bedingung | Mit δ = 0 und q_S = 0 ist das Satz B bei besonderer Kopplung und gleichen Raten [E]. **Der Beweis überzeugt uns nicht** [E]: Er setzt ein kooperatives System voraus, aber I_k' fällt mit wachsendem I_q,k (Ableitung −βckθ). Die Aussage ist damit nicht widerlegt | [V] |
| Chen, Small, Fu 2018, [arXiv 1806.03292](https://arxiv.org/abs/1806.03292) | Netz nach Kontaktzahl, Impfung und Quarantäne. Immunität bleibt, oder Rückkehr aus Q direkt nach S | keine zwei nachlassenden Stufen | [T] |
| Cheng, Wang, Huang 2021, [doi](https://doi.org/10.1016/j.chaos.2021.111502) (PubMed Central) | Netz nach Kontaktzahl, SIQS mit Geburten, global mit Lyapunov-Funktion unter einer Bedingung an die Sättigung | nur eine geschützte Stufe | [V] |
| „Dynamic Analysis … Considering Personal Alert …“, Entropy 2023, [doi](https://doi.org/10.3390/e25101437) (PubMed Central) | Netz nach Kontaktzahl, SIQRS mit Geburten und Tod. Bei R0 > 1 **nur lokal** stabil | nimmt nichts vorweg. Der Beweis der lokalen Stabilität liest die Eigenwerte an der Diagonale ab, das überzeugt mich nicht [E] | [V] |
| Muroya, Enatsu, Kuniya 2013, [doi](https://doi.org/10.1016/j.nonrwa.2012.11.005) | Allgemeine Gruppen, eine Immunstufe, bei R0 > 1 unter Bedingungen | eine Stufe | [V] |
| Earn, McCluskey 2025, [arXiv 2512.11003](https://arxiv.org/abs/2512.11003) | Eine Gruppe, sehr allgemein, aber ohne Rückkehr zu den Empfänglichen | schließt unseren Fall aus | [T] |
| Gatti, Como 2026, [arXiv 2604.21065](https://arxiv.org/abs/2604.21065) | Allgemeines Netz, eine Immunstufe | eine Stufe | [V] in früherer Sitzung |

**Gleichungen von Li u. a. 2014**, aus zweiter Hand nach Zhang, Liu, Xie 2021, [doi](https://doi.org/10.1007/s11071-020-06184-3) [Z]. Ein Buchstabe fehlte im Auszug und ist als ε ergänzt [P]:

```
S' = −βkSθ − αS + δR     I' = βkSθ − (γ+σ)I     Q' = σI − εQ     R' = γI + εQ + αS − δR
```

Zwei weitere Auszüge zum Modell von Wei [Z]:

- Eine Arbeit von 2022 ([doi](https://doi.org/10.1002/mma.8309)) beschreibt es als Modell mit aktiver Immunisierung und Quarantäne. Das passt zur Impfrate α.
- Eine Arbeit von 2024 ([doi](https://doi.org/10.23919/ACC60939.2024.10644701)) übersetzt α in ihr µ, was mit einer Impfrate verträglich ist. Sie nennt aber als Gleichgewicht ohne Infektion E0 = (1, 0, 0, 0). Mit Impfung α > 0 wäre dort S = δ/(α+δ), also kleiner als 1 [E]. Das spricht eher gegen die Impfrate.

**Dieser Widerspruch ist ungeklärt.** Was α bei Wei bedeutet, zeigt erst der Volltext.

Angaben mit „PubMed Central“ stammen aus PubMed. Die Volltexte kamen als ausgelesener Text, Formeln können darin beschädigt sein.

## 5. Öffentliche Lean-Repos

Kein Lean-Beweis von Satz A oder B gefunden, auch nicht für eine Stadt. Fremder Code wurde nicht übersetzt.

| Quelle | Stand und Umfang | Ergebnis |
|---|---|---|
| `facebookresearch/atlas-lean` | Hauptzweig weiter `59c1512`. Volltext nach SIQRS, SIQS, Quarantäne, Immunstufen. Alle 22.665 Zweignamen nach Stichworten, dazu die Dateinamen der 60 neuesten Vorschläge | `StagedWaningImmunity.lean`: eine Stadt, viele Stufen mit Auffrischung, Schwelle und örtliche Aussagen. Zwei Seiten zu SIQRS und SIQS mit Zufall, ohne Netz mit zwei Stufen |
| `lefttosolve-bio/left-to-solve-biology` | Hauptzweig `40df138`, Dateinamen aller 1279 abrufbaren Vorschläge | nur die schon bekannten Themen (Ross-Macdonald, SAIRS, Grenzzyklen) |
| Forks | Zweignamen bei neun Konten: 0thomas, bigdog69-lab, CaseyRDolan, keiichisince1986-bot, wzwzwz9394, wirewedoingthis sowie neelsomani, akiezun, CharlesArnal | nichts zu zwei Immunstufen |
| Palomar | 4630 Einträge, 14 Stichworte über die öffentliche Suche | einziger Treffer zu nachlassender Immunität ist unser eigener Eintrag |
| Websuche | 2 Suchen nach Lean und SIQRS, SIRS, Immunstufen | nur unser Repo und ein einfaches SIR-Modell |

## 6. Was gesucht wurde, und Lücken

**Suchwege:** Websuche, alphaXiv, PubMed, Semantic Scholar (Stichworte und die zitierenden Arbeiten zu Thieme/van den Driessche 1999, Stech/Williams 1981, Hethcote u. a. 1981, Li u. a. 2014, Huang u. a. 2017, Wei u. a. 2018). Themen: Gruppen, Regionen und Netze mit zwei Immunstufen, verteilte Immunitätsdauer, Zeit seit der Genesung, SIQRS, SIQS und SIHRS, auch mit Rückkehr aus Q direkt nach S.

**Lücken**

- **Wei u. a. 2018, Huang u. a. 2017, Li u. a. 2014:** kein freier Volltext gefunden, ScienceDirect ist aus dieser Umgebung nicht erreichbar.
- Stech/Williams 1981 und Hethcote u. a. 1981 weiter nur über andere Arbeiten.
- Springer antwortete mehrfach mit Fehler 503 (Zhang u. a. 2021, [doi](https://doi.org/10.1007/s11071-020-06184-3), SIQRS im Netz). Diese Arbeit ist ungelesen.
- Wang u. a. 2024, [doi](https://doi.org/10.3390/sym16020166), hat der Prüfer gelesen [P]: SIQS mit Geburten, Rückkehr aus I und Q direkt nach S, nur eine geschützte Stufe. Nimmt nichts vorweg.
- Fu und Wang 2022 hatte die erste Fassung übersehen. Die Suche ist also nicht vollständig, weitere Arbeiten unter anderen Modellnamen sind möglich.
- Yang u. a. 2024, [doi](https://doi.org/10.1016/j.jtbi.2024.111964), nur [A]: Netz mit beliebig verteilten Krankheitsphasen. Ob Immunität dort nachlässt, sagt der Abstract nicht.
- Van den Driessche 1983, [doi](https://doi.org/10.1007/978-3-642-87893-0_57), und Kang u. a. 2017, [doi](https://doi.org/10.1016/j.physleta.2017.09.040), sind ungelesen.
- Semantic Scholar brach mehrere Stichwortsuchen wegen Überlastung ab. Eine Suche zu Gruppen mit Zeit seit der Genesung lieferte dort kein Ergebnis, dieselbe Frage lief über die Websuche.
- Die GitHub-Codesuche über fremde Repos steht nicht offen. Bei Forks zählen nur Zweignamen, bei Vorschlägen meist nur Dateinamen.
- Keine Suche wurde von einem Sicherheitsfilter gestoppt.

**Links für einen Versuch im Browser**, der erste entscheidet am meisten:

1. Wei, Xu, Zhou 2018: https://www.sciencedirect.com/science/article/abs/pii/S0378437118310628
2. Huang, Chen, Chen 2017: https://www.sciencedirect.com/science/article/abs/pii/S1007570416302477
3. Li, Wang, Guan 2014: https://doi.org/10.1016/j.cnsns.2013.07.010

Zu klären ist dort: die Gleichungen, was α bedeutet, ob α = 0 erlaubt ist, und unter welchen Bedingungen der Satz für R0 > 1 gilt.

## 7. Vorschlag für die übrigen Dateien

Nicht von mir geändert, weil nicht mein Auftrag:

- `2026-12-22_kernergebnisse.md`, Abschnitte 1 und 2.2, und `STATUS.md`: Verweis auf die SIQRS-Arbeiten und auf Fu und Wang 2022 ergänzen.
- Der registrierte Eintrag 000328 schreibt „Novelty is unknown“ und behauptet für die zwei Immunstufen keine Neuheit. Er wird dadurch nicht falsch. In `lean/formalization.yaml` steht zu zwei Immunstufen in mehreren Städten aber „no source found“. Fu und Wang behaupten davon den Sonderfall der besonderen Kopplung mit gleichen Raten. Bei einer nächsten Fassung ergänzen [P].
