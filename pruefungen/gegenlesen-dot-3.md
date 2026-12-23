# Drittes Gegenlesen durch ChatGPT (Dot): Gegenbeispiel in Eintrag 1

Dieser Kopf stammt von Claude Opus 5.6, der Sitzung, die die Palomar-Texte geschrieben hat. **Der Bericht darunter ist unverändert.**

- **Wer:** ChatGPT (Dot, OpenAI), 23.12.2026, Modellversion nicht bekannt. Justus hat den Bericht übergeben.
- **Gelesen, Stand `e7f6a3d`:** Aussage und Definitionen von `not_every_solution_settles`, der Handbeweis des Übergangs (`grenzuebergang/BEWEIS.md`), die Kette der Lean-Dateien, die geänderten Texte und drei Arbeiten. Die gespeicherten Zahlen hat es nach eigener Angabe mit einem eigenen Programm vollständig geprüft.
- **Nicht geleistet, nach eigener Angabe:** kein Lean-Lauf, die neun älteren Sätze nicht neu geprüft, die Lean-Dateien nicht Zeile für Zeile nachvollzogen, das volle Modell nicht numerisch gerechnet, keine Aussage zur Neuheit.
- **Zeilennummern** im Bericht meinen den Stand `e7f6a3d`. Die Änderungen danach hat es nicht gelesen.
- **Programme:** Das im Anhang genannte ZIP liegt nicht im Repo. Wir haben die Programme nicht ausgeführt, die Zahlen in Abschnitt 3.3 sind also Angaben dieser Gegenlese.

| Befund | Nachgeprüft | Folge |
|---|---|---|
| K1, „only if“ liest sich als notwendige Bedingung | Stimmt. Der Satz gibt nur die Richtung „wenn“ | `formalization.yaml` geändert, fast wie vorgeschlagen |
| K2, Frage von Tang, Teng, Jiang im Wortlaut nicht beantwortet | Stimmt, am Original nachgesehen: (H) auf S. 1512 verlangt I/g(I) „strictly monotone increasing“, kurz davor steht g(I) = I als Beispiel. Die Frage nach (6) und (H*) steht auf S. 1530 unten und S. 1531 oben. In den Städten M sind beide Bedingungen verletzt, nachgerechnet | in Metadaten, EXPLAINER und KURZFASSUNG neu gefasst |
| K3, vier Prüfberichte fehlen am Stand `e7f6a3d` | Stimmt. Sie lagen in eigenen Pull Requests und sind seitdem auf `main` | `main` übernommen. Alle Prüfberichte, die Metadaten, EXPLAINER, KURZFASSUNG, Checkliste und `BEWEIS.md` nennen, liegen jetzt im selben Commit |
| K4, „jeder“ und „fast jeder“ missverständlich | Stimmt | Abstract, EXPLAINER und KURZFASSUNG geändert (Stand `6857924`; danach hat Justus das Abstract durch ein kürzeres ersetzt, das die offene Frage nach fast jedem Start weiter nennt). Statt „open basin“ und „stability of the periodic orbit“ steht im Abstract einfacher, dass für Starts in der Nähe nichts bewiesen ist. In der KURZFASSUNG heißt es „ohne eine solche Zusatzbedingung“ statt „an die Sterberaten“, weil (Z) auch andere Raten und (B) das Gleichgewicht betrifft |
| K5, Kommentar in `constants.py` | Stimmt, das Gegenbeispiel zum Kommentar auch. Die Rechnung benutzt nur die richtige Schranke 1,77 | Kommentar ersetzt, Ausgabe des Programms unverändert |
| K6, 10⁻⁶ im Handbeweis, 10⁻⁵ in Lean | Stimmt. Mit 1,4·10⁻⁶ in `constants.py` gelten alle Ungleichungen weiter. Die Schranke 1,343·10⁻⁶ selbst haben wir nicht nachgerechnet | Hinweis in `BEWEIS.md`, Abschnitt 6. (Z3) selbst bleibt, weil der Handbeweis mit dieser Zahl geprüft ist und Lean ihn nicht benutzt |

---

# Unabhängige Gegenlese: SIRS, Palomar-Eintrag 1 mit dem Gegenbeispiel

**Urteil: trägt mit Textkorrekturen.** Ich habe keinen mathematischen Fehler im neuen Satz oder im Übergang vom Grenzmodell zum echten Modell gefunden. Insbesondere habe ich die im Lean-Code abgelegten Zahlen unabhängig mit direkter Ganzzahlarithmetik geprüft. Das ist erheblich mehr als eine Simulation. Der Schlusssatz ist tatsächlich ein Gegenbeispiel zur *globalen Attraktion* bei erhalten gebliebener Lyapunov-Stabilität des endemischen Gleichgewichts. Vor der Einreichung sollte vor allem der Bezug auf Tang–Teng–Jiang (2015) und eine logisch zu starke Formulierung in den Metadaten präzisiert werden.

Lesestand: [Justus42/sirs-global-stability, PR 150, e7f6a3d7d1b58e1258d77c22785d83f7bb6ea723](https://github.com/Justus42/sirs-global-stability/tree/e7f6a3d7d1b58e1258d77c22785d83f7bb6ea723), 23.12.2026. Nur gelesen und gerechnet; keinerlei Änderungen oder Kommentare im Repository. Andere Commits wurden unten ausdrücklich nur zur Kontrolle der zitierten Prüfberichte geöffnet.

| Gegenstand | Urteil | Belegart und Geltungsbereich |
|---|---|---|
| `not_every_solution_settles`, wörtliche Aussage | trägt | Definitionen und Aussage selbst geprüft |
| Vereinbarkeit mit `threshold_any_deaths` | trägt | logischer Schluss und konkreter Zeuge der Verletzung von Z und B nachgerechnet |
| Papierbeweis, §§1–7 | trägt; kleine Korrektur der Begründung einer Hilfsabschätzung | eigene Algebra und Bruchrechnung, conditional auf Z1–Z6 |
| Numerisches Zertifikat im Lean-Code | trägt nach unabhängiger Ganzzahlprüfung | alle acht Stücke und 200 Paare, Variationsmatrix, inverse Newton-Matrix; keine Stichprobe |
| Übergang zum echten Modell | trägt | Papierargument nachgerechnet; Lean-Beweiskette gelesen, eigener Kernel-Lauf nicht möglich |
| CI am **genau verlangten Commit** | beide Jobs erfolgreich | GitHub-API selbst abgefragt, fremde Ausführung |
| Abstract, Explainer, Kurzfassung | überwiegend präzise; K1–K4 unten | Textabgleich |
| Tang–Teng–Jiang 2015 | eingeschränkte negative Antwort; keine Widerlegung unter dem Wortlaut von (H) | Original, S. 1512 und 1530–1531 |
| Priorität | kein gleiches früheres Beispiel gefunden | begrenzte Literaturrecherche; keine Feststellung der Neuheit |

## 1. Befunde, nach Schwere

### K1 – Mittel: notwendige statt hinreichende Bedingung suggeriert

**Ort:** `lean/formalization.yaml`, alignment, Zeile 447. Die Formulierung „Convergence for R0 > 1 only if every city satisfies condition (Z) or (B)“ liest sich logisch als Notwendigkeit. Der Lean-Satz garantiert die Konvergenz **wenn** jede Stadt wenigstens eine der beiden Bedingungen erfüllt. Das neue Gegenbeispiel widerlegt die universelle Konvergenz ohne Zusatzbedingung; es zeigt nicht, dass die beiden Bedingungen notwendig sind, auch nicht als Disjunktion.

Die übrigen Texte sagen ausdrücklich, dass die Bedingungen nicht als optimal erwiesen sind. Das macht diese Stelle isoliert widersprüchlich.

**Ersatz:**

> For R0 > 1, convergence is guaranteed if every city satisfies condition (Z) or (B). The theorem does not assert that this condition is necessary. SIRS.threshold is a special case, because its order of the death rates implies (Z).

### K2 – Mittel: Tang–Teng–Jiang nicht in voller wörtlicher Allgemeinheit widerlegt

**Ort:** `palomar/KURZFASSUNG.md`, Z. 91; `palomar/EXPLAINER.md`, Z. 290–298; `lean/formalization.yaml`, Z. 171–178.

Die Autoren fragen in der Conclusion, S. 1531, ausdrücklich nach dem Weglassen von (6) **und** (H*). Bei linearer Abhängigkeit von den Empfänglichen lautet eine hinreichende Form der zusätzlichen Bedingung gemäß Corollary 2, S. 1530, `μS_i S_i* ≥ δ_i R_i*`. In der M-Stadt des Gegenbeispiels ist die linke Seite tatsächlich viel kleiner als die rechte. Die Sterberatenordnung (6) scheitert ebenfalls.

**Aber:** Auf S. 1512 geben sie in (H) vor, dass `I/g(I)` streng monoton wächst. Bei `g(I)=I` ist der Quotient konstant. Zwar wird unmittelbar vorher gerade die lineare Inzidenz als Beispiel genannt; die gedruckte Annahme schließt sie wörtlich trotzdem aus. Das Gegenbeispiel trifft daher die **von ihnen ausdrücklich genannte bilineare Modellvariante**, nicht automatisch den noch strengeren Wortlaut ihrer offenen Frage. Es beantwortet auch nicht, was passiert, wenn nur eine der beiden Bedingungen entfällt. Der Explainer und das YAML berücksichtigen den ersten Vorbehalt bereits, aber die Hauptformulierung „In general the answer is no“ bzw. der deutsche Text sind zu stark bzw. unvollständig. Eine perturbative Erweiterung auf strikt gesättigte Inzidenz ist hier nicht geprüft.

**Ersatz im EXPLAINER (entsprechend im YAML):**

> For the bilinear incidence case explicitly mentioned by the authors, simultaneous removal of (6) and (H*) cannot guarantee convergence from every infected start. Strictly speaking, our example does not settle their question under the printed hypothesis (H), which requires I/g(I) to be strictly increasing. It does not settle the effect of removing only one of the two conditions.

**Ersatz in der KURZFASSUNG:**

> Für den von Tang, Teng und Jiang ausdrücklich als Beispiel genannten Fall der bilinearen Ansteckung (g(I)=I) kann die Konvergenz bei gleichzeitigem Weglassen beider Bedingungen scheitern. Ihr gedrucktes (H) verlangt jedoch strenge Monotonie von I/g(I) und schließt diesen Fall wörtlich aus. Diese strengere Frage bleibt damit offen.

Quelle: Q. Tang, Z. Teng, H. Jiang, *Global behaviors for a class of multi-group SIRS epidemic models with nonlinear incidence rate*, Taiwanese J. Math. 19 (2015), 1509–1532; [DOI](https://doi.org/10.11650/tjm.19.2015.4205), [Originalsatz im vollständigen PDF](https://scispace.com/pdf/global-behaviors-for-a-class-of-multi-group-sirs-epidemic-58c3mjcnlg.pdf), (H) und (6) S. 1512, Remark 3/Corollary 2 S. 1530, Conclusion S. 1531. Eigenständig am Original geprüft.

### K3 – Mittel: die Prüfnachweise sind nicht alle im Einreichungs-Commit enthalten

**Ort:** `lean/formalization.yaml`, Z. 423–428; `palomar/CHECKLISTE.md`, Z. 110, 132–137; `verallgemeinerung/ohne-ordnung/grenzuebergang/BEWEIS.md`, Z. 3.

Am exakt verlangten Commit fehlen `pruefungen/pr-140.md`, `pruefungen/pr-140-lean.md`, `pruefungen/pr-146.md` und `pruefungen/palomar-eintrag1-gegenbeispiel.md`. Sowohl der ausgepackte Commit als auch die vier direkten Raw-GitHub-Abfragen am angegebenen SHA bestätigen das (HTTP 404). **Das ist kein Hinweis auf erfundene Prüfungen.** Ich habe alle vier Dateien tatsächlich am [Merge-Commit 8de9e4949d5c35828438521445cc05fc8debfe7e](https://github.com/Justus42/sirs-global-stability/tree/8de9e4949d5c35828438521445cc05fc8debfe7e/pruefungen) gefunden und gelesen. Die Beschreibungen entsprechen ihnen:

- [pr-140.md](https://github.com/Justus42/sirs-global-stability/blob/8de9e4949d5c35828438521445cc05fc8debfe7e/pruefungen/pr-140.md): Handbeweis einschließlich Nachprüfung dba96ec, Zertifikatzahlen damals noch nicht streng belegt.
- [pr-140-lean.md](https://github.com/Justus42/sirs-global-stability/blob/8de9e4949d5c35828438521445cc05fc8debfe7e/pruefungen/pr-140-lean.md): eigenständige ausgeschriebene Aussage und bedingter Lean-Schluss; damals noch kein vollständiges Zertifikat.
- [pr-146.md](https://github.com/Justus42/sirs-global-stability/blob/8de9e4949d5c35828438521445cc05fc8debfe7e/pruefungen/pr-146.md): vollständiges Gegenbeispiel, Prüfungen aller drei Kernel, eigenständige Rechnung und Verfälschungstests; geprüfter Stand 9ad4d42, nachgeprüft 94bbdd1. Kein zeilenweises Lesen des ganzen Beweises.
- [palomar-eintrag1-gegenbeispiel.md](https://github.com/Justus42/sirs-global-stability/blob/8de9e4949d5c35828438521445cc05fc8debfe7e/pruefungen/palomar-eintrag1-gegenbeispiel.md): Lesestand 1ad3717, zehn Aussagen, Comparator, K1–K3 korrigiert im neuen Text.

Die vorhandenen älteren eigenen Prüfreports `gegenlesen-dot.md` und `gegenlesen-dot-2.md` stimmen mit der Zusammenfassung: acht Aussagen und Lean-Bau beim ersten, neunter Satz und eigener Handbeweisabgleich ohne Lean beim zweiten. `pr-135.md` und `pr-135-numerik.md` berichten korrekt über die ältere Papier- bzw. Numerikroute; diese ist vom jetzt streng geprüften Zahlenteil zu unterscheiden.

**Abhilfe:** PR 150 mit den Prüfberichten zusammenführen und dann exakt den finalen Commit zur Einreichung verwenden, oder die vier Berichte in der Metadaten-Datei mit den oben angegebenen festen Links hinterlegen. Nicht so formulieren, als seien alle Berichte relativ zum hier geprüften SHA verfügbar. `KURZFASSUNG.md` Z. 78 („auf main“) und CHECKLISTE sind nach dem tatsächlich eingereichten Stand abzugleichen. Die ausdrückliche Einschränkung „kein Mathematiker hat das gelesen“ ist korrekt beizubehalten.

**CI-Nachtrag:** Für den angeforderten SHA meldet die GitHub-API zwei erfolgreiche Jobs, einschließlich [Build](https://github.com/Justus42/sirs-global-stability/actions/runs/51336811950/job/158597700659) (13:16:52 UTC) und [Build, axiom audit, controls](https://github.com/Justus42/sirs-global-stability/actions/runs/51336811950/job/158614132777) (13:52:25 UTC). Das Workflowfile führt Comparator und Build sowie Verify aus. Dies ist ein positiv verifizierter **fremder** CI-Lauf, nicht mein eigener Lean-Lauf. Nach einem Merge/Textcommit muss der neue SHA wieder geprüft werden.

### K4 – Klein: Quantoren und Abgrenzung noch klarer formulieren

**Ort:** YAML Z. 42, EXPLAINER Z. 106–107, KURZFASSUNG Z. 37–39.

„Refutes convergence for every infected start, not for almost every one“ ist im Kontext gemeint als Widerlegung der universellen Aussage und Offenheit einer Fast-überall-Aussage. Das Englische lässt eine zweite, ungewollte Lesart zu. Ich würde explizit schreiben:

> This refutes the assertion that every infected start converges. Whether almost every infected start converges remains open; no stability of the periodic orbit or open basin of nonconvergent starts is proved.

In der deutschen Kurzfassung außerdem „Ganz ohne Bedingung“ zu „Ohne zusätzliche Bedingung an die Sterberaten“ ändern und ergänzen, dass der Zeuge ohne Impfung und mit bilinearer Ansteckung auskommt. Die numerische mildere Welle als eigene, nicht bewiesene Rechnung belassen. Aus den dokumentierten Störversuchen folgt keine Aussage über alle benachbarten Starts des formal konstruierten Zeugen.

### K5 – Klein: falscher Kommentar bei einer richtigen Hilfsabschätzung

**Ort:** `verallgemeinerung/ohne-ordnung/grenzuebergang/constants.py`, Z. 42; zu BEWEIS.md §4, Z. 98.

Der Kommentar `|phi-y-u| <= phi` ist nicht punktweise richtig: bei `φ=0,067, y=0, u=1,6` wäre der Betrag 1,533. Die Zahlenrechnung und der Handbeweis brauchen aber nur die gleichmäßige Schranke 1,77. Sie gilt, weil `φ>0` und `y+u>0` und deshalb

\[
 |\phi-y-u|\le\max(\phi,y+u)\le\max(1.77,1.6+20\varepsilon)=1.77.
\]

Ich habe mit genau diesem Ersatz nachgerechnet: die angegebene Schranke für \(|H_2|\) trägt, einschließlich der Division durch 0,9. Keine Änderung der Dämpfungsrechnung und kein Fehler im Lemma. Kommentar entsprechend ersetzen.

### K6 – Klein: Papierbedingungen und tatsächlich in Lean benutzte Bedingungen

**Ort:** `BEWEIS.md` §6 Z3, §7; `Certificate.lean` Z. 24–57; `Newton.lean`, Z. 186–246.

Die Dokumentation unterscheidet die Zahlenbedingungen bereits zu Recht. Lean verlangt einen Variationsdefekt von höchstens 10⁻⁵, der Handbeweis schreibt 10⁻⁶. Das ist kein fehlender Eingang in Lean: die dortigen nachfolgenden Schätzungen sind angepasst, der Kontraktionsfaktor dort ist 3/4, nicht 1/2. Der Handbeweis stellt seine alten Zahlenbedingungen ausdrücklich als bedingten Satz dar.

**Zusätzliche Nachrechnung:** Die ganzzahlige Kontrolle unten ergibt sogar eine obere Schranke 1,343·10⁻⁶ für den Variationsdefekt. Das reicht allein nicht zum Nachweis des ursprünglichen Z3, beweist auch nicht dessen Verletzung. Bei großzügiger Rundung auf 1,4·10⁻⁶ passen aber sämtliche Schlusskonstanten von §7 bereits unverändert: β < 1,4·10⁻¹², Selbstabbildung < 4·10⁻⁸, die integrierte Differenzschranke < 1,2·10⁻⁵ D, Kontraktion < 1/2. Das ist eine eigene Kontrolle der Reserve; es bedarf keiner Änderung am Lean-Satz. Wer den Handbeweis ausdrücklich mit dem vorliegenden Zahlensatz verbinden möchte, kann Z3 auf 1,4·10⁻⁶ anheben und an den zwei Stellen in §7 dieselbe Zahl einsetzen.

**Kein schwerer Befund.** Insbesondere ist das keine nachträgliche Reparatur einer fehlenden Zertifikatsannahme.

## 2. Der neue Satz, wörtlich und vollständig

- Es gibt eine natürliche Zahl n und feste reelle Parameter P für endlich viele Städte. W ist ein nichtnegatives irreduzibles Kontaktgewicht (Definition IsIrreducible); alle Genesungs- und Immunitätsverlustraten sind strikt positiv. Impfraten sind null. Alle Sterberaten sind **positiv**: Valid fordert je Stadt entweder alle drei positiv oder alle drei null, und die zusätzlich positive Rate μS wählt die erste Alternative aus.
- Die konstante Geburtenrate ist in jeder Stadt identisch mit deren μS, in der Normierung des krankheits- und impffreien Bestands. Für alle i,j und sogar für alle reellen y gilt g_ij(y)=y. Diese Kurve erfüllt sämtliche Felder von IsSaturating (Nullwert, Monotonie, nichtwachsender Quotient auf der positiven Halbachse, anfangs Quotient 1, lokal Lipschitz auf ℝ). Die Gleichheit des Quotienten ist zugelassen. Kein Widerspruch zwischen „ohne Sättigung“ und Valid.
- Das Vektorfeld ist genau das dreikomponentige SIRS-System des Abstracts. Bei ν=0 ist x₀=1. R₀ ist der komplexe Spektralradius der Matrix mit Einträgen x₀,i W_ij/(γ_j+μI_j), ein nichtnegativer Wert. Die Nenner sind positiv. R₀>1.
- Es gibt eine Zustandsfunktion für alle reellen Zeiten, wobei die Differentialgleichung für alle t≥0 gelten muss. Die Ableitung bei t=0 ist die rechte. Der Anfangszustand ist komponentenweise nichtnegativ; bei offenen Städten wird **nicht** x+y+z=1 erzwungen. Hier sind alle Städte offen. Mindestens eine infizierte Komponente ist ungleich null, aufgrund Nichtnegativität also strikt positiv. Das schließt n=0 unmittelbar aus. Der Zeuge im Beweis beginnt sogar mit allen Komponenten positiv.
- Für **jeden** Zustand e, einschließlich nicht zulässiger, gilt, dass die Lösung für t→∞ nicht gegen e konvergiert. Dies ist stärker als „erreicht das endemische Gleichgewicht nicht“ und nicht bloß eine Aussage über Instabilität.
- Die Quantoren sind existenziell in Netz und Lösung. Der Satz behauptet weder, jedes Netz dieser Klasse oszilliere, noch, alle Lösungen des Zeugen seien nichtkonvergent. Er nennt formal auch nicht die Periodendauer, n=400 oder den Zahlenwert von R₀. Diese zusätzlichen Beschreibungen sind Eigenschaften der tatsächlichen Konstruktion.

Fundstellen: `lean/Challenge.lean` Z. 125–133 (Solves, StableIn); 185–216 (Params, IsSaturating); 234–285 (Zustand, infiziert, Zulässigkeit, R0 und Feld); 319–352 (Valid und Z/B); 363–392 (beide Sätze). `lean/Solution.lean` Z. 145–150 enthält dieselbe Aussage ohne Zusatzannahme und verweist auf `Unified.Unordered.Counterexample.counterexample`.

**Verträglichkeit:** `threshold_any_deaths` gewährleistet auch für das gewählte Netz Existenz, Eindeutigkeit und Invarianz der zulässigen Lösungen sowie genau ein endemisches Gleichgewicht, das Lyapunov-stabil ist. Das ist kein Anspruch auf Attraktion aus jedem Anfangszustand. Aus beiden Sätzen folgt sogar logisch, dass wenigstens eine Stadt beide hinreichenden Bedingungen verletzt. Konkret im M-Typ: mit r=e=K und ν=0 verlangt Z die Ungleichung K ≤ 2(K−√(γδ)), wohingegen γδ=K²−2m und K sehr groß ist. Bei B ist ε_margin ≤ a=K; der dortige Faktor p=(K+1)/K und der vorgegebene Gleichgewichtsdruck ist F≫K(1+p). Also scheitert bereits die erste obere B-Schranke. Dieses Argument betrifft das mathematische Modell, nicht reale Epidemien. Das geburten- und sterbefreie Netzwerk von Gatti und Como liegt weiterhin im positiven Teil des Hauptsatzes.

## 3. Beweisabgleich

### 3.1 Handbeweis (§§1–7)

| Stelle | Eigene Prüfung |
|---|---|
| §1, Raten und Normierung | Positive Nenner; beide Summen γ+μI=δ+μR=K; Koeffizient des Immunrückflusses in der normierten x-Gleichung ergibt F−1 bzw. 1/K. Die normierte krankheitsfreie Größe ist 1. Der Ring ist stark zusammenhängend. |
| §2, (2.1)–(2.9) | Mit Symbolrechnung sämtliche vier schnellen Gleichungen und die zentrale Aufhebung in ζ geprüft. Der Ersatz des tatsächlichen Infektionsdrucks durch den Grenzterm erzeugt genau die beiden angegebenen Reste. Die Umkehrkarte erfordert φ>0, was später tatsächlich gesichert wird. |
| Lemma 1 | Korrekt auch bei rechtsseitigen Ableitungen: bei frühestem Austritt sind aktive Randfunktionen momentan null, werden rechts sofort strikt positiv; die inaktiven bleiben dank Stetigkeit positiv. Endlich viele Funktionen. |
| Lemma 2 | Striktes Einwärtszeigen an allen acht Randseiten. Positivität von v,V,φ und p folgt aus den Intervallen für u,P und den Fehlerschranken. |
| Lemma 3 | Differenz-Dämpfung bleibt auch mit fallender Schranke q(s) erhalten; Kq≥1 nimmt die schlimmsten konstanten Terme auf. K5 präzisiert einen Kommentar. Alle vier Muster der Dämpfung tragen. |
| Lemma 4 | Differenz der Quotienten N/D₀ mit jeweils D₀≥0,067; die Kosten des differierenden Nenners sind mitgerechnet. Die P-Reste sind nach U−Pv=g+k klein. |
| §6, Zahlenbedingungen | M ist quadratisch mit zusätzlicher Phasenzeile. Ein inverses A folgt aus ‖I−AM‖<1, nicht aus einer angenommenen Invertierbarkeit ohne Zertifikat. Unterschiede zum Lean-Zertifikat siehe K6. |
| §7, positiv und global definiert | Anfang aus Ω wird über eine positive Karte zurückgerechnet. Existenz für alle Vorwärtszeiten wird aus dem bereits hergeleiteten Existenz-/Eindeutigkeitssatz übernommen. Es wird nicht angenommen, dass der Grenzprozess selbst global exakt die echte Lösung ist. Zwei getrennte Schlauch-Argumente (einzelne Lösung, Differenz) schließen durch strikte Verbesserung einen vorzeitigen Austritt aus. |
| §7, Fixpunkt | Die Box ist nichtleer, abgeschlossen und vollständig in der angegebenen gewichteten Maximumsnorm. Neu berechnete Schranken reichen für Selbstabbildung und Banach-Kontraktion. Der schnelle Anteil kontrahiert durch q(1)=ε gegenüber q(0)≈κ. Die Phasenbedingung und invertierbare A ergeben im Fixpunkt tatsächliche Drehgleichheit. |
| §7, Nichtkonvergenz | Ein Zeitstück wird wegen Eindeutigkeit und Symmetrie durch Drehung fortgesetzt. Nach endlich vielen Drehungen kehrt die Lösung zu jedem Zeitpunkt zurück. Z6 verhindert, dass die Lösung konstant ist, da ein stationärer drehinvarianter Zustand gleiche u-Werte in allen M-Städten hätte. Zwei Zeitfolgen mit verschiedenen Zuständen schließen jeden Grenzwert aus. |

Die eigenen Bruchrechnungen sind im Anhang dokumentiert. Zur besonders wichtigen Schlussrechnung ergeben sie selbst mit dem in K6 geringfügig gelockerten Variationsdefekt:

`β ≤ 1,322688·10⁻¹² < 1,4·10⁻¹²; Selbstabbildung ≤ 3,740838·10⁻⁸ < 5·10⁻⁸; Kontraktionsfaktor ≤ 0,407334 < 0,5.`

Der Fixpunktsatz ist dabei kein Beweis der Stabilität der Welle unter der ursprünglichen Zeitentwicklung: er wirkt auf eine **andere Abbildung**, nämlich den präconditionierten Newton-Schritt. Diese Unterscheidung ist im Text und im Beweis korrekt.

Für R₀ gibt der direkte Ringproduktschluss des Papiers √((K+1)(1+cK)/K) ≈ 5,335729·10¹⁴. Der Lean-Beweis benutzt stattdessen den Aussterbensatz bei R₀≤1 und die bewiesene Nichtkonvergenz. Beides ergibt dieselbe strikte Schwellenlage; der konkrete Zahlenwert stammt aus dem Handbeweis.

### 3.2 Lean-Kette

Die Verbindung der Zahlen mit der Aussage ist nicht nur ein vorausgesetztes Axiom:

1. `Certificate.lean`, Struktur Certificate, gibt Dauer, positive Kurvenbereiche, rechtsseitige Ableitungen, Wellen- und Variationsdefekte, Drehfehler, Geschwindigkeits- und Wachstumsgrenzen, Anfangsidentität der Variation, inverse Newton-Matrix und Nichtkonstanz an. Die Felder reichen für den verwendeten Beweis. Insbesondere ist `V` nur eine zertifizierte Näherung der Variationsmatrix; die echte Differenzabschätzung wird anschließend aus den Differentialgleichungen gewonnen.
2. `Network.lean`, Z. 26–65, 73–92, 118 ff.: Raten, Normierungen, Graph und Rückrechnung sind konkret definiert; die Invarianz des Modells unter der Rotation und die Irreduzibilität werden hergeleitet.
3. `FastSlow`, `Difference`, `Remainder`, `Limit`, `Shadow`, `Step`: Beweiskette für die tatsächlichen Größen und Unterschiede, mit leicht anderen skalierten schnellen Koordinaten und Zahlen. Ich habe sie entlang der Übergänge gelesen, nicht jede Lean-Taktik neu ausgeführt. `Newton.lean` Z. 186–246 benutzt Eigenabschätzung der Matrix, Selbstabbildung und Banach mit Faktor 3/4; Z. 248–278 stellt Drehung sowie Nichtkonstanz fest.
4. `Main.lean` Z. 46–69: positive Rückrechnung, Existenz der globalen echten Lösung; Z. 73–102: Rückrechnung des gedrehten Zustands; Z. 105–143: aus Zertifikat und Ringtransitivität folgt die eigentliche Aussage. `Rotation.lean` Z. 56–97 nutzt Eindeutigkeit und endliche Ordnung der Permutation, zwei divergierende Zeitfolgen und den nichtstationären Start; dann erzwingt der Aussterbensatz R₀>1.
5. `CertificateData/Main.lean` Z. 91–130 beweist **Nonempty (Certificate (Fin 200) prev)** und füllt gerade alle Felder. `Fields.lean` Z. 82–158, 187 ff. verbindet die stückweisen Polynome und rationalen Fehlerschranken mit den kontinuierlichen Aussagen. `WaveOk*`, `VarOk*`, `MatrixOk` usw. verwenden Kernel-Entscheidung über endliche Daten.
6. `Final.lean` Z. 22–23 eliminiert das Zertifikat in der bedingten Aussage. `Solution.lean` Z. 150 übernimmt direkt diesen Schlusssatz. In den neuen produktiven Counterexample-Dateien habe ich bei statischer Suche kein `sorry`, `admit`, `axiom`, `native_decide` gefunden. Die absichtliche Lücke in `Challenge.lean` ist die Aufgabenstellung und nicht die Lösung. Die zehn Namen einschließlich des neuen stehen in `lean/comparator.json`.

Kein versteckter Eingang, der nur die Welle voraussetzt und deren Existenz außerhalb des Pakets lässt.

### 3.3 Eigene vollständige Zahlenkontrolle

Der Python-Prüfer im Anhang wurde eigens geschrieben. Er liest die Hexzahlen am geprüften Commit, benutzt gewöhnliche vorzeichenbehaftete Koeffizienten und direkte Polynommultiplikation, nicht die Bitpackungs- und Absolutwerttricks aus Lean. Über das gesamte Stückintervall wird ein Polynom mittels der Betragskoeffizientensumme bzw. quadratischer Bernstein-Hülle plus Rest majorisiert, nicht nur an Knoten getestet.

- 1.600 Paare (200 mal 8 Stücke): z,q, vier angenäherte Variationskoeffizienten, Residuen, Bereiche, Drehfehler, Nahtgleichheiten.
- 3.200 Variationszeilen: direkte Rekonstruktion aus den ganzzahligen Taylorrekursionen, Prüfung der gespeicherten Übergänge und der Identität am Anfang, einschließlich der zwei zusätzlichen Ziffern für den Residuenterm des Vorgängers, Zeilennormen.
- 401×401 Newton-Matrix: direkt aufgebaut aus der **ungerundeten** rationalen Endvariation, Drehmatrix, Phasenzeile und gerundeter Geschwindigkeit. Die Geschwindigkeitsrundung wurde separat rational geprüft und in der Fehlernorm mit eingerechnet. Das ganzzahlige Matrixprodukt ist vor der Ausführung gegen Überlauf abgeschätzt.

| Größe | Eigenständig berechnete konservative Schranke | Lean-Bedingung |
|---|---:|---:|
| Wellenfehler in Logkoordinaten, vollständig | ≤3,731·10⁻¹⁶ | ≤10⁻¹³ |
| Defekt der Variationsmatrix, vollständig | ≤1,343·10⁻⁶ | ≤10⁻⁵ |
| Zeilennorm der Variationsmatrix | ≤2,5070 | ≤2,6 |
| Geschwindigkeit | ≤1,4400 | ≤1,5 |
| Wachstumsrate | ≤1,560001 | ≤1,6 |
| ‖A‖ | 2749,817872 | ≤3600 |
| ‖I−AM‖ einschließlich Rundungsunsicherheit | ≤0,026976 | ≤0,2 |
| ‖Dh‖ (zusätzlich für den Papierbeweis) | ≤5,032297 | ≤5,1 |

Alle Stückverbindungen stimmen exakt; die Drehung am Ende liegt innerhalb der verlangten rationalen Schranken. Der Anfangswert von z liegt zwischen 0,0820677 und 1,5072018; das Nichtkonstanzkriterium ist mit großem Abstand erfüllt. τ̄≈1,0000467860977043. Die Zahlen oben sind zur Anzeige nach oben gerundet; intern werden ganze Zahlen und exakte Brüche verwendet.

Als zusätzliche unabhängige **Gleitkomma-Kontrolle**, nicht als Beweis, habe ich das 400-dimensionale Grenzmodell ab dem dekodierten Anfangszustand mit DOP853 numerisch integriert. Nach τ̄ betrug die maximale Abweichung vom um ein Paar gedrehten Anfang 1,65·10⁻¹³. Dabei habe ich keinen neuen Startwert gesucht. Die vollen 1.200 steifen Gleichungen bei den extremen Raten habe ich nicht numerisch integriert; die geprüfte analytische Übertragung ist gerade dafür vorgesehen.

## 4. Literatur

### 4.1 Die drei verlangten Arbeiten

| Quelle (Original) | Ergebnis und Urteil |
|---|---|
| Scarabel, Coldwell, Cassidy, *Genuine and spurious bistability in a simple epidemic model with waning immunity*, [arXiv:2511.09196v1, §§2, 4.2](https://arxiv.org/html/2511.09196v1) | Die genuine Bistabilität ist eine numerisch verfolgte Bifurkation mit stabilem endemischem Gleichgewicht und stabiler periodischer Bahn. Infektiosität und Dauer der Infektion/Immunität sind altersabhängig modelliert, nicht das hier betrachtete autonome Dreikompartiment-Modell. EXPLAINER Z. 307–308 richtig eingeordnet. |
| Li, Song, Zhang, Zhou, *Time-periodic solutions of an SIS epidemic model*, [arXiv:2610.29062v1, Theorem 1.1 und §4](https://arxiv.org/html/2610.29062v1) | Das Resultat 1.1 betrifft ein räumliches Reaktions-Diffusions-SIS-Modell mit zeitlich konstanten glatten Raten, Standardinzidenz und größerer Diffusionsrate der Infizierten; es gibt ein eindeutiges endemisches Gleichgewicht und eine strikt positive nichtkonstante periodische klassische Lösung. Die diskrete Mehrpatch-Aussage in §4 beweist lokale Instabilität in vier Patches, nicht dort automatisch dieselbe Periodizität. Die Repo-Angabe ist richtig; „reaction–diffusion SIS model“ wäre etwas präziser als nur „SIS model with migration“. Keine Gleichsetzung mit SIRS ohne Migration. |
| Tang, Teng, Jiang 2015, [Original](https://scispace.com/pdf/global-behaviors-for-a-class-of-multi-group-sirs-epidemic-58c3mjcnlg.pdf) | K2: beide Bedingungen verletzt, aber nur im bilinearen Fall, der laut Wortlaut von (H) ausgeschlossen ist. Präzisierung nötig, kein Einwand gegen den eigenen Gegenbeispielsatz. |

Ich habe diese Aussagen am Original überprüft, nicht die vollständigen Beweise der fremden Arbeiten nachgerechnet.

### 4.2 Weitere Nachsuche nach einem älteren gleichen Gegenbeispiel

Gesucht habe ich insbesondere mit Kombinationen von `multigroup SIRS`, `constant rates`, `bilinear incidence`, `periodic solution/orbit`, `heterogeneous death rates`, `counterexample global stability`, einschließlich früherer Arbeiten zu Hethcote/Thieme und Literatur im Tang-Artikel. Entscheidend ist die Modellklasse: konstante Raten, nur S/I/R pro Gruppe, bilinearer Infektionsfluss zwischen Gruppen, keine Migration oder Verzögerung, keine zeitabhängigen Parameter.

- Hethcote, *Periodicity and Stability in Epidemic Models*, [zugänglicher Text](https://indico.ictp.it/event/a02113/contribution/3/material/0/0.pdf), S. 75–76: Mehrgruppenmodelle und Gleichgewichte; die dort beschriebenen Periodizitätsphänomene mit verzögerter Immunität sind keine gleiche Konstruktion. Relevante Stellen gelesen, nicht das gesamte Quellenverzeichnis verfolgt.
- Muroya, Enatsu, Kuniya, *Global stability for a multi-group SIRS epidemic model with varying population sizes* (2013), [DOI](https://doi.org/10.1016/j.nonrwa.2012.11.005): bekannt aus dem Originalzitat und der Diskussion bei Tang et al., mit Zusatzannahmen zur Sterberatenordnung bzw. Stabilität. Kein gleiches Gegenbeispiel in den überprüften Angaben; nicht im Volltext erneut gelesen.
- *An SIRS model with a nonlinear incidence rate* (2007), [DOI](https://doi.org/10.1016/j.chaos.2006.04.022): der Verlagsabstract nennt schon stabile Grenzzyklen und Koexistenz verschiedener Attraktoren. Das nichtlineare Einpopulationsmodell ist nicht die behauptete Mehrgruppenklasse mit linearer Inzidenz. Abstract, nicht vollständiger Beweis.
- Die gefundenen Arbeiten zu Diffusion, Standardinzidenz, zeitlicher Verzögerung, nichtmonotoner Inzidenz oder Stochastik sind keine direkten Vorwegnahmen. Zum Beispiel [Travelling waves and global attractivity of an SIRS disease model with spatial diffusion and temporary immunity](https://www.sciencedirect.com/science/article/abs/pii/S0096300313009776) (Verlagsabstract/Modellvorschau) enthält eine andere räumliche und zeitverzögerte Modellarchitektur.
- Ältere nur teilweise zugängliche Arbeiten (insbesondere zu Mehrgruppen-Stabilität) bleiben eine Recherchegrenze. Aus der Nichtauffindbarkeit folgt keine Priorität.

**Urteil:** Ich fand kein früheres gleiches Gegenbeispiel in der genau abgegrenzten Klasse. Der Eintrag bleibt in seiner vorsichtigen Form „no such example found in a limited search“ vertretbar; keine Aussage „first example“ oder „the first proof of periodic epidemics“. Das mathematisch interessante Merkmal ist hier nicht Periodizität an sich, sondern ihr Auftreten trotz eines eindeutigen Lyapunov-stabilen endemischen Gleichgewichts in einem autonomen, bilinearen Mehrgruppen-SIRS-Modell ohne weitere Zustände.

## 5. Prüfstatus und Vorschlag zur Metadaten-Ergänzung

**Selbst geprüft:** gepinnte Aussage und Definitionen; Konsistenz der Quantoren und Z/B; Modellgleichungen, Handbeweis und entscheidende algebraische und numerische Schranken; eigene vollständige Kontrolle der gespeicherten Kurve, Variationsdaten und Newton-Matrix; separater numerischer Lauf des Grenzmodells; geänderte Texte; Originalstellen der drei Literaturarbeiten; GitHub-Status am angegebenen SHA; Vorhandensein und Angaben der Prüfberichte am konkret genannten anderen SHA.

**Gelesen:** die benannten Lean-Beweisdateien einschließlich der Einbettung des Zahlenteils; die vorangegangenen Prüfberichte; weitere Literatur nur in dem beschriebenen Umfang. Keine erneute Vollprüfung aller neun Alt-Sätze.

**Nicht durchgeführt:** eigener Lean-Bau oder Comparator in dieser Sitzung; im verfügbaren Cloud-Rechner waren weder lean, lake noch elan noch die Mathlib-Build-Artefakte vorhanden. Die erfolgreichen öffentlichen CI-Jobs sind bestätigt, ersetzen nicht einen eigenen lokalen Lauf. Keine unabhängige Ausführung der drei Kernel durch mich in dieser Sitzung. Keine vollständige Zeile-für-Zeile-Neuformalisation der Lean-Dateien. Keine numerische Integration des vollen extrem steifen Modells. Keine vollständige Prioritätsfeststellung. Kein Nachweis der Stabilität der Welle, keine Bestimmung ihres Einzugsbereichs und keine Behauptung über fast alle Starts.

**Ersatz für den nun veralteten Hinweis in YAML review und EXPLAINER Who did what, nach Aufnahme dieses Berichts:**

> ChatGPT (OpenAI, Dot; exact model version not verified), in a third independent reading of commit e7f6a3d, checked the new statement, its compatibility with the threshold theorem, the conditional paper proof and its constants, and independently checked the stored rational data for all wave pieces, the variation and the inverse Newton matrix. It also recomputed the reduced wave numerically from the supplied initial data, checked the changed texts against the cited literature and found no mathematical error. It requested textual precision about sufficient conditions, the literal hypotheses of Tang et al. (2015), and the location of review reports. It did not run Lean in that session and did not recheck the nine earlier theorems.

**Empfehlung:** K1–K3 korrigieren, K4–K6 präzisieren, Satz und Beweis nicht zurückziehen. Prüffassung und die mitgelieferten Nachweise beim tatsächlich eingereichten SHA zusammenhalten. Ich sehe keinen mathematischen Einwand gegen die neue Aussage.

## Anhang: Wiederholung der Rechnungen

Separates ZIP mit `arith_dot150.py`, `check_dot150.py` und `output.txt`. Beide sind meine Prüfer; die öffentlichen Eingabedaten bleiben im Repository. Ausführen mit Python 3, SymPy, NumPy und SciPy; der zweite Prüfer erwartet als Argument die lokale Lesekopie des exakten Commits. Alle ganzzahligen und rationalen Assertions sind erfolgreich; die numerische DOP853-Zahl kann je nach Bibliotheksversion geringfügig variieren. Die Skripte und der Bericht ändern nichts im Repository.

Prüfer: ChatGPT (OpenAI, Dot; genaue Modellversion nicht zuverlässig bekannt).
