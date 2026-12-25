# Sind die zwei neuen Immunitätssätze in Lean neu?

Stand 25.12.2026, abends, Claude Opus 5.6 (KI). **Kein Prüfurteil, noch nicht gegengelesen.** „Nicht gefunden“ heißt nicht „neu“.

**Gegenstand**

- **Satz A**, zwei Immunstufen mit Geburten im Städtenetz: `SIRS.ImmuneBirths.thresholdTheorem`, Klartext `verallgemeinerung/immunstufen-geburten-lean/BEWEIS.md`.
- **Satz B**, Schutz in zwei Zuständen, der später nachlässt: `SIRS.LateWaning.thresholdTheorem`, Klartext `verallgemeinerung/schutzkurven-spaet-lean/BEWEIS.md`.

Leseart: **[V]** Volltext, **[T]** Volltext in Teilen, **[A]** nur Abstract oder Suchauszug, **[Z]** nur über andere Arbeiten, **[E]** eigene Folgerung, ungeprüft.

## 1. Antwort

| | Satz A (mit Geburten) | Satz B (direkter Verlust möglich) |
|---|---|---|
| **Eine Stadt** | **bekannt**, seit 1999 und unabhängig davon als Quarantäne-Modell | **im Kern bekannt**: globale Stabilität bei R0 > 1 folgt aus dem Kriterium von Stech und Williams 1981 ([Z], [E]) |
| **Netz mit besonderer Kopplung** (Gruppen nach Zahl der Kontakte, überall gleiche Raten) | **Teile bekannt**, vielleicht dieser ganze Sonderfall (Huang u. a. 2017, Wei u. a. 2018, beide nur [A]) | **vielleicht weitgehend bekannt** (Wei u. a. 2018, nur [A], Umrechnung in Abschnitt 3) |
| **Beliebiges Netz, Raten je Stadt verschieden** | **nichts gefunden** | **nichts gefunden** |
| **Beweis in Lean von anderen** | **nichts gefunden** | **nichts gefunden** |

**Neu gegenüber unseren bisherigen Notizen:** Unter dem Namen **SIQRS** gibt es eine Reihe von Arbeiten, die unsere früheren Suchen nicht erfasst haben. Q steht für Quarantäne. Wer in Quarantäne ist, steckt niemanden an und kann nicht angesteckt werden. Mathematisch ist Q deshalb eine erste Immunstufe und R die zweite. Der Satz „Netz: nichts gefunden“ in `2026-12-22_kernergebnisse.md`, Abschnitte 1 und 2.2, ist damit zu weit. Er gilt nach heutigem Stand nur für allgemeine Netze, nicht für die besondere Kopplung.

## 2. Empfehlung zum Palomar-Eintrag

**Jetzt kein eigener Eintrag.** Drei Gründe:

1. **Der Zuwachs ist klein.** Zwei Immunstufen im beliebigen Netz ohne Geburten stehen schon im registrierten Eintrag PALOMAR-2026-12-24-000328 (dort „Stages“, Punkt 3). Satz A fügt Geburten hinzu, Satz B den direkten Verlust aus dem ersten Zustand.
2. **Die zwei nächsten Arbeiten sind ungelesen** (Wei u. a. 2018, Huang u. a. 2017). Ohne sie lässt sich nicht genau sagen, welcher Teil bekannt ist.
3. Für eine Stadt sind beide Sätze im Kern bekannt.

Entscheidet Justus sich später dafür, dann besser **ein** gemeinsamer Eintrag für beide Sätze, ausdrücklich als Erweiterung von Punkt 3 des ersten Eintrags. Tragfähig wäre dann nur diese Aussage: beliebige unzerlegbare Netze, alle Raten je Stadt verschieden, keine Bedingung an die Raten, Beweis in Lean. Nicht tragfähig sind „neu“, „erstmals“ und jede Neuheit für eine Stadt oder für zwei Immunstufen an sich.

Möglicher Wortlaut, nur als Vorschlag für den Neuheitssatz:

> Novelty is unknown. For one population the results are essentially known (Stech and Williams 1981; Thieme and van den Driessche 1999), also under the name SIQRS, where quarantine plays the role of the first immune stage. For networks grouped by number of contacts, with equal rates in all groups, global stability of SIQRS models has been studied by Huang, Chen and Chen (2017) and by Wei, Xu and Zhou (2018); we have seen only the abstracts. In a limited search we found no such theorem for general irreducible networks with rates that differ between cities.

## 3. Warum die Quarantäne-Modelle zählen

**Das Modell.** Infizierte kommen mit Anteil p in Quarantäne (Q) und genesen mit Anteil 1 − p direkt (R). Aus Q geht es mit Rate η nach R, aus R mit Rate δ nach S. γ ist die gesamte Rate, mit der jemand aufhört, ansteckend zu sein.

```
Q' = pγ I − (η + μ) Q        R' = (1−p)γ I + η Q − (δ + μ) R
```

**p = 1** (alle über Q) mit Geburten ist genau Satz A mit z₁ = Q, z₂ = R, δ₁ = η, δ₂ = δ [E].

**p < 1** ohne Geburten (μ = 0) hat dieselbe Schutzkurve wie Satz B mit [E]

```
δ₁ = pδ,   ε = (1−p)δ,   δ₂ = η
Q = p z₁ + ((δ−η)/δ) z₂,   R = (1−p) z₁ + (η/δ) z₂,   Q + R = z₁ + z₂
```

Der Zufluss nach S stimmt überein: δR = ε z₁ + δ₂ z₂. Die Gleichungen für Q und R folgen aus denen für z₁ und z₂. Ich habe das mit 2000 zufälligen Sätzen von Brüchen exakt nachgerechnet, nicht in Lean.
Umgekehrt gehört zu jeder Wahl der Raten in Satz B genau ein solches p, nämlich p = δ₁/(δ₁+ε).

**Grenze der Umrechnung:** Ein Start mit Q, R ≥ 0 kann auf z₁ < 0 oder z₂ < 0 führen und umgekehrt. Starts ohne Immune und ohne Quarantäne (Q = R = 0) passen immer. Für andere Starts ist die Übertragung der globalen Aussage hier nicht gezeigt.

**Mit Geburten und p < 1** entsteht Satz B mit Geburten. Den haben wir nicht bewiesen, er steckt weder in A noch in B.

**Das Netz dort ist ein Sonderfall.** Die Gruppen sind Menschen mit gleich vielen Kontakten k. Es gilt W_kj = β·k·j·P(j)/⟨k⟩, also ein Produkt aus einem Faktor für k und einem für j (Rang 1). Alle Gruppen haben dieselben Raten. Das ist unzerlegbar und in unseren Sätzen enthalten [E]. Ein allgemeines Städtenetz ist nicht von dieser Form.

## 4. Die nächsten Arbeiten

| Arbeit | Was sie zeigt | Verhältnis | Leseart |
|---|---|---|---|
| Thieme, van den Driessche 1999, [doi](https://doi.org/10.1090/fic/021/38) | Eine Stadt, zwei Stufen, Geburten, Tod in jeder Stufe | enthält Satz A für eine Stadt mit μ > 0 | [V] in einer früheren Sitzung, heute nicht erneut |
| Stech, Williams 1981, [doi](https://doi.org/10.1007/BF00275827) | Eine Stadt ohne Geburten, Kriterium an die Schutzkurve | trifft auf Satz B immer zu, siehe `schutzkurven-spaet/SATZ.md`, Folgerung 2a | [Z] |
| Zhou, Jiang, Dai, Hayat 2021, [doi](https://doi.org/10.1007/s11071-020-06151-y) (über PubMed Central) | Eine Stadt, SIQRS mit Geburten, Todesfällen und direkter Genesung. Für das Modell ohne Zufall steht dort: R0 ≤ 1 stirbt aus, R0 > 1 global stabil | Fast Satz A für eine Stadt, dazu Satz B **mit** Geburten. Alle Raten sind dort positiv, die Grenzfälle p = 1 und „keine Todesfälle“ sind also streng genommen nicht erfasst. Kein Beweis an dieser Stelle, für die Schwelle R0 verweist die Arbeit auf Ma und Zhou | [T] |
| Hening u. a. 2024, [arXiv 2406.01718](https://arxiv.org/abs/2406.01718) | Nennt dieses Verhalten für eine Stadt „well known“ | wie oben | [T] |
| **Li, Wang, Guan 2014**, [doi](https://doi.org/10.1016/j.cnsns.2013.07.010) | Netz nach Kontaktzahl, SIQRS. Aussterben, Fortbestehen der Infektion | Vorläufer | [A] |
| **Huang, Chen, Chen 2017**, [doi](https://doi.org/10.1016/j.cnsns.2016.07.014) | Netz nach Kontaktzahl, SIQRS mit Geburten, Sterben und Impfung. Laut Suchauszug läuft bei R0 > 1 alles ins Gleichgewicht, aber nur unter Bedingungen | am nächsten an Satz A | [A] |
| **Wei, Xu, Zhou 2018**, [doi](https://doi.org/10.1016/j.physa.2018.08.119) | Modell von Li u. a. 2014. Gleichgewicht mit Infektion global stabil. Der Abstract nennt keine Bedingung | könnte Satz B, vielleicht auch einen Teil von A, bei besonderer Kopplung vorwegnehmen. Hängt von den Gleichungen ab, die ich nicht kenne | [A] |
| Chen, Small, Fu 2018, [arXiv 1806.03292](https://arxiv.org/abs/1806.03292) | Netz nach Kontaktzahl, Impfung und Quarantäne. Immunität bleibt, oder Rückkehr aus Q direkt nach S | keine zwei nachlassenden Stufen | [T] |
| Cheng, Wang, Huang 2021, [doi](https://doi.org/10.1016/j.chaos.2021.111502) (PubMed Central) | Netz nach Kontaktzahl, SIQS mit Geburten, global mit Lyapunov-Funktion unter einer Bedingung an die Sättigung | nur eine geschützte Stufe | [V] |
| „Dynamic Analysis … Considering Personal Alert …“, Entropy 2023, [doi](https://doi.org/10.3390/e25101437) (PubMed Central) | Netz nach Kontaktzahl, SIQRS mit Geburten und Tod. Bei R0 > 1 **nur lokal** stabil | nimmt nichts vorweg. Der Beweis der lokalen Stabilität liest die Eigenwerte an der Diagonale ab, das überzeugt mich nicht [E] | [V] |
| Muroya, Enatsu, Kuniya 2013, [doi](https://doi.org/10.1016/j.nonrwa.2012.11.005) | Allgemeine Gruppen, eine Immunstufe, bei R0 > 1 unter Bedingungen | eine Stufe | [V] |
| Djaoue u. a. 2026, [arXiv 2603.15201](https://arxiv.org/abs/2603.15201) | Menschen und Mücken, Immunitätsverlust hängt von der Zeit seit der Genesung ab. Globale Stabilität bei R0 > 1 bleibt laut Abstract offen | zeigt, dass schon zwei gekoppelte Gruppen 2026 als offen galten | [A] |
| Earn, McCluskey 2025, [arXiv 2512.11003](https://arxiv.org/abs/2512.11003) | Eine Gruppe, sehr allgemein, aber ohne Rückkehr zu den Empfänglichen | schließt unseren Fall aus | [T] |
| Gatti, Como 2026, [arXiv 2604.21065](https://arxiv.org/abs/2604.21065) | Allgemeines Netz, eine Immunstufe | eine Stufe | [V] in früherer Sitzung |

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
- Springer antwortete mehrfach mit Fehler 503 (Zhang u. a. 2021, [doi](https://doi.org/10.1007/s11071-020-06184-3), SIQRS im Netz). MDPI ist gesperrt (Wang u. a. 2024, [doi](https://doi.org/10.3390/sym16020166), Netz mit Geburten, Impfung und Quarantäne, laut Abstract global stabil). Beide sind ungelesen.
- Yang u. a. 2024, [doi](https://doi.org/10.1016/j.jtbi.2024.111964), nur [A]: Netz mit beliebig verteilten Krankheitsphasen. Ob Immunität dort nachlässt, sagt der Abstract nicht.
- Van den Driessche 1983, [doi](https://doi.org/10.1007/978-3-642-87893-0_57), und Kang u. a. 2017, [doi](https://doi.org/10.1016/j.physleta.2017.09.040), sind ungelesen.
- Semantic Scholar brach mehrere Stichwortsuchen wegen Überlastung ab. Eine Suche zu Gruppen mit Zeit seit der Genesung lieferte dort kein Ergebnis, dieselbe Frage lief über die Websuche.
- Die GitHub-Codesuche über fremde Repos steht nicht offen. Bei Forks zählen nur Zweignamen, bei Vorschlägen meist nur Dateinamen.
- Keine Suche wurde von einem Sicherheitsfilter gestoppt.

**Links für einen Versuch im Browser**, der erste entscheidet am meisten:

1. Wei, Xu, Zhou 2018: https://www.sciencedirect.com/science/article/abs/pii/S0378437118310628
2. Huang, Chen, Chen 2017: https://www.sciencedirect.com/science/article/abs/pii/S1007570416302477
3. Li, Wang, Guan 2014: https://doi.org/10.1016/j.cnsns.2013.07.010
4. Wang u. a. 2024, frei zugänglich: https://www.mdpi.com/2073-8994/16/2/166

Zu klären ist dort: die Gleichungen, ob Geburten vorkommen, ob es neben I → Q auch I → R gibt, und unter welchen Bedingungen der Satz für R0 > 1 gilt.

## 7. Vorschlag für die übrigen Dateien

Nicht von mir geändert, weil nicht mein Auftrag:

- `2026-12-22_kernergebnisse.md`, Abschnitte 1 und 2.2, und `STATUS.md`: Verweis auf die SIQRS-Arbeiten ergänzen.
- Der registrierte Eintrag 000328 schreibt „Novelty is unknown“ und behauptet für die zwei Immunstufen keine Neuheit. Er wird dadurch nicht falsch.
