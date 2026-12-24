# Netzsatz mit Todesfällen und geimpften Neugeborenen: Was ist schon bekannt?

Stand 24.12.2026, Claude Opus 5.6. Kein Prüfurteil. „Nicht gefunden“ heißt nicht „neu“.
Nur gelesen, kein fremder Code übersetzt oder ausgeführt, niemanden angeschrieben.

**Womit verglichen wurde:** mit der erweiterten Aussage des Netzsatzes (Pull Request 196, Kopf `c3996b9`,
`lean/SIRS/FatalNetwork/Statement.lean`). Sie beschreibt mehrere Städte mit zwei ansteckenden Stadien, nachlassender
Immunität, Impfung der Empfänglichen und der Neugeborenen und zusätzlichen Todesfällen in jedem Stadium. Gerechnet
wird mit Zahlen von Menschen, nicht mit Anteilen. Für R0 ≤ 1 geht es um das Erlöschen, für R0 > 1 um genau einen
endemischen Zustand und seine globale Stabilität. Diese Stabilität verlangt in jeder Stadt eine Bedingung an die Raten,
unten **Stadtbedingung** genannt (im Palomar-Entwurf `Covered`). Der Status dieser Aussage steht in `STATUS.md`.

Frühere Suchen: [fremde Lean-Repos](2026-12-24_lean-repos.md) und
[Vermutung 15 im Netz](2026-12-23_vermutung-15-netz-langsame-impfung.md).

## 1. Ergebnis

1. **Mehrere Städte:** Ich habe keine Arbeit und kein Lean-Repo gefunden, das die volle Aussage enthält
   (zwei ansteckende Stadien, nachlassende Immunität und Todesfälle durch die Krankheit in einem Netz).
   Geimpfte Neugeborene in einem Netz fand ich nur in zwei Preprints mit anderer Kopplung. Dort fehlt die
   globale Stabilität des endemischen Zustands bei nachlassender Immunität.
2. **Eine Stadt:** Hier gibt es deutlich mehr Vorarbeit, als wir bisher genannt hatten. **Heute gefunden und wichtig:
   Lu und Lu 2018**, ein SEIRS-Modell mit Todesfällen durch die Krankheit. Laut Abstract ist die globale Stabilität
   dort ohne Einschränkung an Immunitätsverlust und Sterberate bewiesen. Der Volltext fehlt.
3. **Lean:** In sntntHb steht für eine Stadt mit Todesfällen im zweiten Stadium eine lokale Stabilitätsaussage
   ohne unsere Stadtbedingung. Sie deckt also auch Raten ab, für die unser Satz zur Stabilität nichts sagt.

„Nicht gefunden“ heißt nur das. Die Lücken stehen in Abschnitt 7.

**Lesestand:** [V] Volltext gelesen. [T] Volltext lag vor, nur die einschlägigen Teile gelesen.
[A] nur Abstract oder Auszug. [Z] nur aus zweiter Hand. [E] eigene, ungeprüfte Überlegung.

## 2. Vorschlag für den Abstract

> In limited searches of papers, preprints and public Lean repositories, which ended on 24 December 2026, we found
> no proof of the full result for several cities. Some older papers, known to us only from abstracts, excerpts or a
> review, may overlap with it in part: Fan et al. (2018) and Thieme (1983) if the first stage is not infectious, and
> Essak and Boukanjime (2023) and Lu and Lu (2017, 2018) for one city.

Falls Platz ist, zusätzlich zum Lean-Beweis in sntntHb:

> For one city with deaths only in the second stage, a public Lean repository (sntntHb) states local stability
> without our extra condition; we have not checked that proof.

Eine Aussage wie „für eine Stadt ist nichts bekannt“ wäre nach diesem Stand nicht haltbar.

## 3. Fachartikel zu mehreren Städten oder Gruppen

| Arbeit | Gelesen | Was sie zeigt | Abstand zu unserer Aussage |
|---|---|---|---|
| Li, Wang, Jin, Yan, Zhao 2026, [10.1007/s12190-026-02864-2](https://doi.org/10.1007/s12190-026-02864-2) | [V] | SIRS in Gruppen mit Todesfällen. Global für R0 > 1 nur ohne Todesfälle und unter einer Bedingung | Ein Stadium, Ansteckung nach Anteilen |
| Ottaviano, Sensi, Sottile 2023, [arXiv 2202.02993](https://arxiv.org/abs/2202.02993) | [T] | SAIRS in Gruppen mit Impfung, unter Bedingungen | Keine Todesfälle durch die Krankheit (dort als Erweiterung genannt), keine geimpften Neugeborenen |
| Muroya, Enatsu, Kuniya 2013, [10.1016/j.nonrwa.2012.11.005](https://doi.org/10.1016/j.nonrwa.2012.11.005) | [T] | SIRS in Gruppen, wechselnde Größe, Todesfälle, unter Zusatzbedingungen | Ein Stadium |
| Muroya, Kuniya 2014, [10.1016/j.aml.2014.07.005](https://doi.org/10.1016/j.aml.2014.07.005) | [V] | Wie oben, andere Bedingungen | Ein Stadium |
| Fan 2014, [10.1155/2014/154725](https://doi.org/10.1155/2014/154725) | [V] | Dasselbe Modell mit Zufallsrauschen | Kein eigener Satz ohne Rauschen |
| MSIRS in Gruppen 2014, [10.1186/1687-1847-2014-270](https://doi.org/10.1186/1687-1847-2014-270) | [A] | Wechselnde Größe, für R0 > 1 stabil unter „some conditions“ | Ein ansteckendes Stadium. Bedingungen unbekannt |
| Guo, Li, Shuai 2012, [10.3934/mbe.2012.9.393](https://doi.org/10.3934/mbe.2012.9.393) | [A] | Viele Gruppen, viele Stadien | Dauerhafte Immunität. Nachlassende laut Auszug nur als mögliche Abwandlung |
| Wang, Yu, Tessmer, Kuniya, Omori 2017 (über PubMed), [10.1186/s12976-017-0059-4](https://doi.org/10.1186/s12976-017-0059-4) | [A] | SVIRI in Gruppen, Impfschutz lässt nach, global für R0 ≤ 1 und R0 > 1 | Genesene werden wieder ansteckend (Rückfall) statt wieder empfänglich |
| Diallo, Ezzinbi, Outada, Sallet 2026 (über PubMed), [10.1371/journal.pone.0352960](https://doi.org/10.1371/journal.pone.0352960) | [A] | 13 Klassen, auch nach Alter. Bei nachlassender Immunität Existenz eines endemischen Zustands | Laut Abstract keine globale Stabilität des endemischen Zustands |
| Fan u. a. 2018, Thieme 1983 | [A], [Z] | Mögliche Teilüberschneidung, wenn das erste Stadium nicht ansteckt | Volltexte fehlen weiter |
| Luo u. a. 2021 | [Z] | Satz 7 laut einer fremden, von uns nicht geprüften Lesung nur für dauerhafte Immunität | Volltext steht aus |

Die Übersicht [arXiv 2301.11947](https://arxiv.org/abs/2301.11947) [T] nennt kein Gruppenmodell mit zwei Stadien,
Todesfällen und nachlassender Immunität.

## 4. Geimpfte Neugeborene in Netzen

| Arbeit | Gelesen | Was sie zeigt | Abstand |
|---|---|---|---|
| SVIRS auf gewichtetem Netz, [arXiv 2503.17529](https://arxiv.org/abs/2503.17529) | [T] | Ein Anteil der Neugeborenen ist geimpft. Endemische globale Stabilität (Satz 2.2(b)) nur ohne Immunitätsverlust nach Infektion | Kopplung durch Diffusion, nur natürlicher Tod. Nächster Fund zu diesem Punkt |
| Wohn- und Reisemodell, [arXiv 2611.01555](https://arxiv.org/abs/2611.01555) | [T] | SVIRS mit geimpften Neugeborenen. Globale Stabilität wird dort als offen bezeichnet (Anhang A.2) | Ansteckung nach Anteilen, Reisebewegung |
| Weitere Gruppenmodelle mit Impfung: [10.1142/S1793524518500687](https://doi.org/10.1142/S1793524518500687), [10.1007/s10440-016-0044-7](https://doi.org/10.1007/s10440-016-0044-7), [10.3934/mbe.2015.12.1083](https://doi.org/10.3934/mbe.2015.12.1083), Kuniya 2013 (PII S1468121812002015) | [A] | Globale Stabilität mit Impfung | Kein Immunitätsverlust nach Infektion, geimpfte Neugeborene nicht erwähnt |

Mathematisch ist dieser Zusatz vermutlich klein [E]. Avram u. a. 2022 sagen für ihr Modell mit einer Stadt Ähnliches.
Ich würde ihn im Abstract nicht hervorheben.

## 5. Eine Stadt

- **Lu und Lu 2018**, Math. Biosci. 296, 17–25 (über PubMed), [10.1016/j.mbs.2017.11.010](https://doi.org/10.1016/j.mbs.2017.11.010) [A].
  SEIRS mit Todesfällen durch die Krankheit und wechselnder Bevölkerungsgröße. Laut Abstract ist der endemische
  Zustand global stabil, wenn er eindeutig ist, ohne die früheren Einschränkungen an Immunitätsverlust und
  Sterberate. **Unbekannt:** ob Geburten konstant sind und ob die Ansteckung nach Zahlen oder Anteilen läuft. Die
  Vorgängerarbeiten mit „varying total population size“ rechnen meist mit Anteilen, dann wäre es ein anderes Modell [E].
  Trifft es unser Modell, so deckt es eine Stadt mit nicht ansteckendem erstem Stadium ohne Impfung ab.
- **Lu und Lu 2017**, [10.1016/j.nonrwa.2016.12.005](https://doi.org/10.1016/j.nonrwa.2016.12.005) [A, Auszug].
  SEIRS, vollständige Antwort auf eine Vermutung von Liu, Hethcote und Levin. Bedingungen unbekannt.
- **Nakata, Enatsu, Inaba, Kuniya, Muroya, Takeuchi 2014**, SUT J. Math. 50, 205–245,
  [10.55937/sut/1424972727](https://doi.org/10.55937/sut/1424972727) [A, Auszug]. SEIRS, endemischer Zustand global stabil.
- **van den Driessche, Li, Muldowney 1999** [A]. SEIRS nur bei sehr kleinem oder sehr großem Immunitätsverlust.
- **Essak und Boukanjime 2023**, [10.1016/j.nonrwa.2023.103887](https://doi.org/10.1016/j.nonrwa.2023.103887) [A, Auszüge].
  Das inhaltlich nächste Modell: SAIRS mit beiden Impfungen (auch Neugeborene), Todesfällen und Behandlung. Für R0 > 1
  mit nachlassender Immunität global stabil nur „under certain conditions“. Diese Bedingungen kennen wir nicht. Wir
  können deshalb nicht sagen, ob unsere weiter sind.
- **Avram, Adenane, Halanay 2022**, [arXiv 2205.03700](https://arxiv.org/abs/2205.03700) [T]. Lineare Geburten und Ansteckung
  nach Anteilen. Ihre Näherung „SAIRS-FA“ ist unser Modell für eine Stadt mit Todesfällen nur im zweiten Stadium.
  Bewiesen: Formel und Eindeutigkeit des endemischen Zustands (Lemma 1). Lokale Stabilität ist dort Vermutung
  (Bemerkung 8), globale Stabilität offen mit Simulationen.
- **Tang, Teng, Abdurahman 2017**, [10.1007/s40840-016-0315-5](https://doi.org/10.1007/s40840-016-0315-5) [V]. SIRS, ein Stadium, drei
  Sterberaten, Impfung unter einer Schranke.
- **Adda und Bichara 2011**, [arXiv 1112.2662](https://arxiv.org/abs/1112.2662) [V]. SIRS, ein Stadium, verschiedene Sterberaten. Global
  stabil ohne Bedingung, aber die Geburten gleichen alle Todesfälle aus, die Bevölkerung bleibt konstant. Anderes Modell.
- **Peralta u. a. 2015**, [10.1155/2015/341854](https://doi.org/10.1155/2015/341854) [A]. Geimpfte Neugeborene und Todesfälle, Immunität nach
  Infektion offenbar dauerhaft.
- **Earn und McCluskey 2025**, [arXiv 2512.11003](https://arxiv.org/abs/2512.11003) [T]. Beliebig viele Stadien, kein Immunitätsverlust.
- **Avram u. a. 2026**, [arXiv 2605.24629](https://arxiv.org/abs/2605.24629) [T]. Mit Rückfluss zu den Empfänglichen folgt globale
  Stabilität nicht mehr automatisch (Satz 8).

### Quelle der Ross-Macdonald-Aufgabe

Djaoue, Richard, Perasso, Damakoa 2026, [arXiv 2603.15201](https://arxiv.org/abs/2603.15201) [T, einschlägige Seiten].
Für das Modell mit Todesfällen und nachlassender Immunität beweisen sie: Erlöschen für R0 ≤ 1, genau einen
endemischen Zustand für R0 > 1 (Satz 7) und lokale Stabilität nur ohne Immunitätsverlust (Satz 8). Globale Stabilität
stützen sie nur auf Simulationen. Die Zeitschriftenfassung (PII S1468121826001161) nennt den Beweis laut Abstract offen.
Diese Quelle nimmt unsere Aussage also nicht vorweg. Den Lean-Beweis zu dieser Aufgabe (bigdog69-lab, `a679fb5`) muss
der Eintrag weiter nennen.

Verwandt, über PubMed: ein Wirt-Überträger-Modell mit Todesfällen und nachlassender Immunität von 2013,
[10.1155/2013/710917](https://doi.org/10.1155/2013/710917) [V]. Es behauptet globale Stabilität für R0 > 1, rechnet aber mit Anteilen und
linearen Geburten. Im Beweis wird β1 > 2δ gebraucht, der Satz nennt das nicht [E]. Anderes Modell, nicht zitieren nötig.

## 6. Fremde Lean-Repos gegen die neue Aussage

| Datei | Inhalt | Verhältnis zu uns |
|---|---|---|
| atlas-lean, `library/Domains/Biology/Epidemiology/SIRSDiseaseMortality.lean` [T], nach [arXiv 2204.00953](https://arxiv.org/abs/2204.00953) | Eine Bevölkerung, ein Stadium, wechselnde Größe, Todesfälle. Eindeutiger Zustand, Stabilität, Anziehung | Ansteckung nach Anteilen, anderes Modell. Keines enthält das andere |
| sntntHb, `SIRPHEpidemicResolution.lean` (`SAIRSFAModel`) [T] | Eine Stadt, unsere Gleichungen mit Todesfällen nur im zweiten Stadium, Impfung, ohne geimpfte Neugeborene. Satz `sairs_fa_endemic_locally_asymptotically_stable`: alle Eigenwerte haben für R0 > 1 negativen Realteil | Nur lokal und algebraisch, keine Lösungen der Gleichungen. Gilt aber ohne unsere Stadtbedingung. Nennen |
| bigdog69-lab, `a679fb5` [T] | Ross-Macdonald mit Todesfällen, zwei Gruppen | Nach unserer Einordnung in unserer Aussage enthalten. Weiter nennen |

Folgerung aus sntntHb [E]: In einer Stadt mit Todesfällen nur im zweiten Stadium gibt es außerhalb der Stadtbedingung
kein lokales Gegenbeispiel, falls der dortige Beweis stimmt. Über mehrere Städte sagt das nichts.

Ein Stichwortlauf über 4.293 Dateien von atlas-lean und rund 12.600 Fassungen aus Pull Requests und Zweigen ergab kein
Netzmodell mit Todesfällen und nachlassender Immunität, ebenso die Aufgabenliste von lefttosolve-bio außer
Ross-Macdonald.

## 7. Suchwege und Lücken

**Suchwege, alle am 24.12.2026:** Websuche; alphaXiv (vier Suchen, auch nur ab Juni 2025); PubMed (drei Suchen; die
Netzsuche ergab 7 Treffer, zwei davon einschlägig und oben genannt); zbMATH (sechs Abfragen, eine mit Serverfehler,
drei ohne Treffer); Semantic Scholar, zitierende Arbeiten nach Titel und Abstract gesichtet zu Essak/Boukanjime (7),
Muroya u. a. 2013 (86), Ottaviano u. a. (14), arXiv 2109.05122 (69), Li u. a. 2026 (0); Literaturlisten der gelesenen
Arbeiten; Lean-Repos über Git (atlas-lean, lefttosolve-bio, sntntHb und bekannte Kopien).

**Lücken:**
- Nicht im Volltext gelesen: Lu und Lu 2017 und 2018, Essak und Boukanjime, Nakata u. a., MSIRS 2014, Peralta u. a.,
  Guo/Li/Shuai 2012, Fan u. a. 2018, Thieme 1983, Luo u. a. 2021.
- Nur der Titel bekannt: [10.1186/s13662-025-04042-3](https://doi.org/10.1186/s13662-025-04042-3) (SAIRS in Gruppen mit
  Rauschen, 2025) und [10.3390/math14234516](https://doi.org/10.3390/math14234516) (SAIR, 2026).
- Nicht durchsucht: MathSciNet, Google Scholar, chinesische Datenbanken, Lean-Code auf ganz GitHub, Kommentare in
  fremden Pull Requests. Semantic Scholar lieferte zu Avram u. a. 2022 keine Zitate.
- Der Lauf über atlas-lean war eine Stichwortsuche in ausgewählten Ordnern.

**Was am meisten bringen würde:** der Volltext von Lu und Lu 2018. Frei zugänglich und im Browser vermutlich zu öffnen
sind MSIRS 2014, Peralta 2015 und wohl Nakata u. a. 2014 (Project Euclid). Aus dieser Umgebung waren sie nicht erreichbar.
