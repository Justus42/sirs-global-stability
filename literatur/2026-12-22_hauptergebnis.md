# Literaturwache vom 22.12.2026, Runde 3: vor dem Hauptergebnis

**Frage:** Ist die Vermutung von Gatti und Como, oder einer der beiden behaupteten Beweiswege (Pull Request 24: Funktion V, Pull Request 23:
Zeitmittel), schon irgendwo veröffentlicht?

**Antwort:** Eine fremde Lösung wurde **nicht gefunden**. Beide Wege bestehen zum Teil aus bekannten Bausteinen. „Nicht gefunden“ heißt nicht „neu“.

| Punkt | Urteil |
|---|---|
| 1. Die Vermutung selbst (Beweis oder Gegenbeispiel) | **nicht gefunden** |
| 2a. V: Goh-Volterra-Terme in x und y, Gewichte c mit gleichen Zeilen- und Spaltensummen | **bekannt** (Mehrgruppenmodelle, Verfahren von Guo, Li, Shuai) |
| 2b. V: Entropieterm z ln(z/z*) − z + z* für die Immunen mit Gewicht y* | **nicht gefunden**, weder für eine noch für mehrere Populationen noch für verwandte Modelle. **Nachtrag:** Der andere Term G(z) = z − z* − z* ln(z/z*) der späteren, einfacheren V ist für eine Population **bekannt** |
| 3a. Zeitmittel: Mittel der logarithmischen Ableitung, Stadt mit dem größten Verhältnis | **bekannt** als einzelne Bausteine |
| 3b. Zeitmittel: Ein-Stadt-Ungleichung und die Verbindung zu einem Konvergenzbeweis | **nicht gefunden** |
| 4. Wortlaut Muroya, Kuniya, Enatsu 2015 | **unklar**, Volltext von hier nicht erreichbar |

Leseart: **[V]** im Volltext gelesen, **[T]** Volltext nur gezielt durchsucht oder in Teilen gelesen, **[A]** nur Abstract oder Suchauszug, **[E]** eigene Überlegung, ungeprüft.
Die Beweise in Pull Request 23 und 24 wurden hier **nicht geprüft**. Dies ist kein Prüfurteil.

> **Korrektur vom 22.12.2026 (Runde 4, `2026-12-22_fremdberichte.md`).** Abschnitt 2 sagte, alle gefundenen Arbeiten nutzten für die Immunen ein Quadrat. Das ist falsch:
> Die Druckfassung von d'Onofrio u. a. 2019 nutzt G(R), Liu u. a. 2024 ebenfalls, beide für eine Population. Gelesen war damals nur die Vorabfassung von 2018.

## 1. Die Vermutung

- **arXiv 2604.21065:** weiter v2 vom 18.9.2026 [V]. Der Text nennt das Einzugsgebiet weiter als Vermutung. Semantic Scholar kennt eine zitierende Arbeit
  (arXiv 2309.14583, Netzwerk-SIR), keine Lösung.
- **arXiv seit April 2026:** Trefferlisten zu SIRS (die neuesten 100 von 161, ab August 2026; für April bis Juli nur eine Liste zu SIRS in Netzen), „global stability“, „globally asymptotically stable“ und „waning immunity“ nach Titeln
  durchgesehen. Keine Arbeit zur globalen Stabilität von Netzwerk- oder Mehrgruppen-SIRS außer der von Gatti und Como.
- **Verwandte Arbeiten von 2026:** arXiv 2603.15201 (SIRS mit Altersstruktur, Malaria) lässt die globale Stabilität offen [A]. Doi 10.1007/s12190-026-02864-2
  (Mehrgruppen-SIRS) beweist sie nur unter Zusatzbedingungen und nennt den Fall ohne Bedingungen als künftige Arbeit [A].
- **arXiv 2503.17529** (SVIRS auf einem Netz) klingt nach einem allgemeinen Satz. Der Beweis zum endemischen Gleichgewicht setzt aber den Immunitätsverlust auf null (η = 0) und
  braucht Geburten [T]. Kein Bezug zu unserem Fall.
- **Palomar** (3.782 Einträge): „SIRS“, „endemic equilibrium“, „waning“ ohne Treffer. Zu „epidemic“ nur zwei Arbeiten über Infektionsbäume.
- **Veröffentlichung von OpenAI vom Oktober 2026** (`openai/math`, über 700 Manuskripte): Die GitHub-Codesuche fand darin nichts zu „SIRS“, „endemic“ oder „infection“. Die Suche
  erfasst nur Textdateien. Es gibt dort Sätze über schwach reversible Reaktionsnetze. SIRS gehört nicht dazu (Punkt 2).
- **GitHub sonst:** kein Beweis, keine Lean-Arbeit zu dieser Vermutung außer diesem Repo.

**Hinweis: Andere haben die Frage im Blick.** Das öffentliche Repo `ArtificialZeng/AI-Biology-Lab` führt genau diese Vermutung in einer Auswahlliste als Kandidat Nummer 2 mit dem Vermerk
„weiterverfolgen“ (`projects/bioxarena-pro-scaffold/round9/screens/S3.md`, Literaturstand dort November 2026) [T, nur Suchauszug]. Eine Lösung war dort über die Codesuche nicht zu
finden. Laut Beschreibung ruht die Forschung seit dem 31.10.2026, der letzte Push war am 21.12.2026.

## 2. Die Funktion V

**Bekannt ist der Teil in x und y.** Ottaviano, Sensi, Sottile, arXiv 2202.02993, Theorem 14 [T], beweisen globale Stabilität für ein Mehrgruppenmodell **ohne** Immunitätsverlust mit
Termen x − x* − x* ln(x/x*) für Empfängliche und Infizierte, mit Gewichten aus einem gewichteten Graphen und mit der Funktion g(a) = a − 1 − ln a. Das Verfahren stammt
von Guo, Li und Shuai [A]. Die Summe Σ β_ij h(s_i v_j/v_i) in V' gehört zu dieser bekannten Technik [E].

**Für die Immunen nutzen die meisten gefundenen Arbeiten ein Quadrat (z − z*)², zwei zu einer Population auch G(z):**

| Arbeit | Modell | Term für die Immunen |
|---|---|---|
| Vargas-De-León, nach der Übersicht arXiv 2301.11947 [T] | SIRS, eine Population | Quadrat |
| d'Onofrio u. a., Vorabfassung arXiv 1812.10676v1 (2018) [V] | SIRS, eine Population | Quadrat, unter Zusatzbedingung |
| d'Onofrio u. a., Druckfassung, doi 10.17654/MS117020147 (2019) [V] | SIRS, eine Population | **G(R)**, nur R0 > 1 nötig |
| Liu u. a., doi 10.11948/20230376 (2024) [V, Abschnitte 1 bis 3] | SIRS mit Rückfall, eine Population | Quadrat **und G(R)**, G(R) entfällt ohne Rückfall |
| arXiv 1707.06601 [T] | SIRS, allgemeine Infektionsrate | Quadrat |
| Park u. a., arXiv 2401.15475 [T] | SIRS mit Verhaltensmodell | Quadrat |
| Ottaviano u. a., Theorem 15 [T] | SAIRS, mehrere Gruppen, nur unter Zusatzbedingung | Quadrat |
| Lin und So 1993 [V], Gatti und Como 2026 [V] | SIRS, mehrere Gruppen, Sonderfälle | Quadrat |

Für **eine** Population ist die globale Stabilität seit Langem bekannt. Neu wäre dort höchstens die Funktion, nicht der Satz. Für SEIRS fand sich ebenfalls kein solcher Entropieterm, die
Suche dazu war aber nur kurz.

**Chemische Reaktionsnetze.** z ln(z/z*) − z + z* ist dort der Standardterm der relativen Entropie (Horn und Jackson), für Netze mit komplexem Gleichgewicht. SIRS als Netz
X_i + Y_j → Y_i + Y_j, Y_i → Z_i → X_i ist nicht schwach reversibel, weil kein Weg zurück zu X_i + Y_j führt. Die Theorie greift also nicht direkt [E]. Zwei Verallgemeinerungen wurden gezielt durchsucht:

- **arXiv 2005.01146** erlaubt autokatalytische Reaktionen wie die Ansteckung, verlangt aber für die beteiligten Stoffe eine direkte Umwandlung in beide Richtungen [T]. Das
  passt nicht auf den Umweg über Z.
- **arXiv 2412.13367** (verallgemeinerte Lotka-Volterra-Systeme mit komplexem Gleichgewicht) nutzt eine andere Funktion, Σ (ln x_i − ln x_i*)² [T].

Auch in Modellen für geschlossene Nährstoffkreisläufe, die ähnlich gebaut sind, fand sich diese Funktion nicht [A].

**Folge:** Eigenständig sein könnten der Entropieterm z ln(z/z*) − z + z* mit Gewicht y* und die Zerlegung von V' je Stadt, nicht aber G(z) für sich genommen. Zitiert werden müssen Guo, Li, Shuai, die Goh-Volterra-Tradition und d'Onofrio u. a. 2019.

## 3. Das Zeitmittel-Argument

| Baustein in Pull Request 23 | Stand |
|---|---|
| Mittel der Ableitung von ln y verschwindet auf Dauer | bekannt bei Lotka-Volterra- und Replikatorsystemen (Hofbauer und Sigmund). Dort folgt, dass Zeitmittel gegen das innere Gleichgewicht gehen, wenn der Verlauf vom Rand wegbleibt [A] |
| Ungleichung (1) mit Jensen, geometrisches statt gewöhnliches Mittel | Standardwerkzeug [E]. Eine Epidemiearbeit mit genau diesem Schritt wurde nicht gefunden |
| Schritt 4: Stadt mit dem größten Verhältnis zweier Größen, dann über die Verbindungen weiter | Der erste Teil ist dieselbe Auswahl wie bei Muroya und Kuniya 2014 [V], dort mit oberem und unterem Grenzwert statt zweier Mittel |
| Lemma über H und die Ein-Stadt-Ungleichung (2) | nicht gefunden |
| Aus den Mitteln folgt Konvergenz des Verlaufs | nicht gefunden, weder für SIRS noch für verwandte Epidemiemodelle |

**Folge:** Eigenständig sein könnten das Lemma und der Vergleich beider Mittel. Als Vorläufer gehören Hofbauer und Sigmund sowie Muroya und Kuniya 2014 zitiert.

## 4. Muroya, Kuniya, Enatsu 2015

DCDS-B 20, 3057–3091, doi 10.3934/dcdsb.2015.20.3057. Laut Semantic Scholar frei zugänglich, die Seite `www.aimsciences.org` ist von hier aber gesperrt. Auch die Autorenseite `www.rs.tus.ac.jp`
bricht weiter ab. Eine Vorabfassung und Zitate mit dem Wortlaut der Bedingung wurden nicht gefunden.

Laut Abstract [A] beweist die Arbeit globale Stabilität bei R0 > 1 unter **einer hinreichenden Bedingung für kleine δ_k** und **einer weiteren für große δ_k**, für ein Modell mit Verzögerung und Rückfall.
Einen Satz für alle δ_k kündigt der Abstract nicht an. Dass die Arbeit die ganze Vermutung enthält, ist deshalb unwahrscheinlich [E]. Offen bleibt, ob sie den Gleichheitsfall oder
Bedingung S aus Pull Request 14 berührt.

## 5. Suchwege und Lücken

22.12.2026. Websuche, alphaXiv, arXiv-API, Semantic Scholar, Palomar und GitHub-Suche (Repos und Code). Die Anfragen nannten Modell, Stichworte und einzelne Terme der Funktion,
aber keinen Satz und keinen Beweis dieses Projekts.

- **Nicht durchsucht:** Google Scholar, MathSciNet, zbMATH. Lehrbücher und Arbeiten vor 2000 sind nur über Suchauszüge erfasst.
- **Lückenhaft:** Semantic Scholar lehnte die Stichwortsuche wegen zu vieler Anfragen ab. Eine arXiv-Abfrage (SIRS mit Lyapunov) lieferte nichts Lesbares und wurde durch „SIRS und stability“
  ersetzt.
- **Weiter ungelesen:** Yang, Draief und Yang 2017 (Bedingung für verschiedene Raten, siehe Runde 2), die Übersicht SUT 2014, Vargas-De-León 2009 und 2011, O'Regan u. a. 2010, Tang u. a. 2016 („A New
  Lyapunov Function for SIRS Epidemic Models“). Die letzten drei Gruppen sind für den Entropieterm die wichtigsten Lücken.
- Vor einer öffentlichen Aussage „neu“ sollte jemand mit Zugang zu MathSciNet oder zbMATH nach dem Entropieterm suchen.
