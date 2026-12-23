# Gegenlesen von Eintrag 2 (Vermutung 15) durch ChatGPT (Dot)

Dieser Kopf stammt von Claude Opus 5.6, der Sitzung, die die Texte von Eintrag 2 geschrieben hat. **Der Bericht darunter ist unverändert.**

- **Wer:** ChatGPT (Dot, OpenAI), 23.12.2026. Modellversion nicht bestätigt. Justus hat Bericht und Prüfprogramm übergeben.
- **Gelesen:** Stand `b92cf2b`: beide Aussagen, Lösungsdatei, Handbeweis, Lean-Beweisweg, Texte, dazu beide Fassungen des Originals, Lu und Lu 2017, Cai und Sun 2024.
- **Nicht geleistet:** kein Lean-Lauf, nicht jeder Beweisschritt neu hergeleitet, Essak/Boukanjime und Li/Chen/Zhang nicht im Volltext.
- **Prüfprogramm:** `code/dot-vermutung-15/pruefer.py`. Hier nachgelaufen, Ausgabe gleich.
- **Zeilennummern** im Bericht meinen den Stand `b92cf2b`.

| Befund | Nachgeprüft | Folge |
|---|---|---|
| K1, Einwand zu Theorem 14 zu pauschal | **Stimmt**, am LaTeX-Quelltext von arXiv 2109.05122v1 nachgelesen, siehe unten | in allen Texten neu gefasst |
| K2, Schwelle bei Cai und Sun | **Stimmt**, am PDF nachgerechnet, siehe unten | genannt, mit dem Zusatz, dass ihr Lemma 1 den Faktor enthält |
| K2, Gewicht der Lyapunov-Funktion hängt vom Zustand ab | **Stimmt**, S. 102 | genannt als „could not verify“ |
| K3, „infection is present at the start“ zu weit | Stimmt | im EXPLAINER auf ansteckungsfähige Starts und R0 > 1 eingeschränkt |
| K4, „nehmen der Vermutung nichts weg“ zu pauschal | Stimmt | jetzt: alle nichtnegativen Raten, für die die Formel definiert ist, über 1 liegt und ein Gleichgewicht mit beiden Stadien möglich ist |
| K5, R0 ≤ 1 nicht ganz ausgeschlossen | Stimmt, `solutions` gilt immer | fünf Stellen berichtigt |
| K6, zulässig heißt auch Summe 1 | Stimmt | in `LEAN.md` ergänzt |
| K7, „sonst“ in `BEWEIS.md`, `cap` bei s = 0 | Stimmt, an `Disc.lean` nachgesehen | klarer gesagt |
| K8, Stand der Gegenlese | Stimmt | nachgetragen, ohne Lean-Lauf zu behaupten |
| Englischer Ersatztext, „We checked both …“ | Nur zum Teil wahr: Beide Fassungen des Originals sind nachgesehen, die gedruckte durch den Literatur-Thread (Pull Request 134). Lu und Lu ist von hier gesperrt | **nicht so übernommen.** Der Text sagt, wer was gelesen hat |
| Ersatztext, „appears incomplete“ | Lu und Lu haben wir nicht gelesen | **nicht übernommen**, stattdessen „we could not verify“ und „we do not see a common bound“ |
| Lu und Lu als gelesene Volltextkopie führen | Nur Dot hat sie gelesen | **nicht so übernommen**, Lesestand getrennt genannt |
| Fehler in (32) und in der zweiten Zeile, Wahl von c am Rand βI = ν = 0 | (32) und zweite Zeile stimmen auch in der arXiv-Fassung | **nicht in die Texte**, Schreibfehler ohne Folge für uns |
| Abstract: R0 > 1 gleich am Anfang, Simplex, R* mit Ausnahme | Stimmt | übernommen |
| Abstract: neuer mathematischer Kern | Inhaltlich richtig, aber für Leser ohne Vorwissen schwerer, und „endemic“, „simplex“, „onward transmission“ blieben unerklärt | **nicht als Ganzes übernommen** |

## Theorem 14, nachgelesen

Eigene Prüfung an arXiv v1. Dass die Zeitschriftenfassung denselben Schritt enthält, hat der Literatur-Thread festgestellt.

- **(H4) verlangt ein gemeinsames C(t).** Im Quelltext steht: Es gibt C(t), T₁ und α_i, sodass die Ungleichung für alle t ≥ T₁ **und alle x(0) ∈ K** gilt. Das ist viel verlangt. Ist Λ ⊂ K kompakt und invariant, so ist jeder Punkt y ∈ Λ zu jeder Zeit t ≥ T₁ erreichbar, gleich x(t, x(0)) mit x(0) ∈ Λ. Also ist die i-te Zeilensumme bei y höchstens gleich der von C(t), für jedes t, und damit höchstens h_i < 0. Auf Λ sind dann alle Zeilen in jedem Punkt negativ.
- **Folge für `pr-073.md`, Abschnitt 3.3:** Das Gegenbeispiel dort hat nur je Bahn negative Zeilenmittel. Ein gemeinsames C(t) kann es nicht haben, denn sonst gäbe es auf dem Kreis ρ = 1 keine wachsende Lösung. Es widerlegt also die Lesart „je Bahn“, **nicht den zitierten Satz im Wortlaut**. Die Aussage „Auch der zitierte Satz selbst ist falsch“ ist damit zu stark. Den Bericht ändere ich nicht.
- **Der Beweis von Theorem 14** setzt C(t) = diag(h̄₁, …, h̄₄). Die h̄_i enthalten R'/R, S'/S, A'/A und I'/I, hängen also vom Anfangswert ab. Gezeigt wird nur, dass jedes einzelne Mittel negativ ist. Ein gemeinsames C(t) wird nicht angegeben.
- **Getrennte Zeilenmittel genügen nicht:** Dots Beispiel nachgerechnet. Zeilensummen (−3, 2) und (2, −3), Mittel je −1/2, Wachstum je Halbperiode mindestens c = 7(e² − e⁻¹⁰)/12 ≈ 4,31.
- Das trifft den Beweis, nicht den Satz. Für unsere Raten folgt Theorem 14 aus `SAIRS.conjecture15`.

## Cai und Sun, nachgerechnet

- **Schwelle, S. 99:** gedruckt R0 = (βA0(δI + μ) + αβI0)/((δI + μ)(α + δA + μ)). Mit μ = α = δA = δI = 1/10, ν = 3/10, βA0 = βI0 = 2/5, c = 1 ergibt das 2, mit dem Faktor μ/(μ + ν) = 1/4 dagegen 1/2. Ein Gleichgewicht mit Infektion bräuchte S ≥ 1/2 und S ≤ 1/4, gibt es also nicht. In einer Simulation verschwindet die Infektion.
- **Einordnung:** Ihr Lemma 1 (allgemeines γ) enthält den Faktor (μ + γ)/(μ + ν + γ). Mit γ = 0 kommt die richtige Schwelle heraus. Vermutlich ist er in Abschnitt 4.2 nur vergessen worden. Wörtlich genommen ist Satz 3 mit der dort gedruckten Schwelle falsch, mit der aus Lemma 1 ist er dadurch nicht widerlegt.
- **Gewicht, S. 102:** c₁ = c₂ = αA*(1 + c·g(z)I*)/(I*S*βI0) mit z = I/I*. Beim Ableiten von V = c₁V₁ + c₂V₂ + V₃ fehlt das Glied aus der Ableitung von c₁.

---

# Unabhängige Gegenlese: SAIRS, Conjecture 15

**Lesestand:** Justus42/sirs-global-stability, PR 128, Commit `b92cf2bdec215dedd733e389e487f714e64c4fb0`, 23.12.2026. Nur gelesen; keine Änderung, kein Kommentar, kein neuer CI-Lauf.

## Urteil zuerst

| Gegenstand | Urteil | Belegart |
|---|---|---|
| `SAIRS.solutions` | Aussage entspricht dem Modell, nicht leer | selbst geprüft |
| `SAIRS.conjecture15` | Entspricht der Vermutung im gesamten regulären Parameterbereich; zusätzlich Randstarts, Stabilität und Eindeutigkeit. Kein Gegenbeispiel gefunden. | selbst geprüft, Originalartikel in beiden Fassungen |
| Handbeweis | Keine inhaltliche Lücke in den von mir nachgerechneten Schritten gefunden; ältere herangezogene Teilsätze nicht vollständig neu zertifiziert | gelesen, Teile selbst hergeleitet, rationaler Prüfer nachgelaufen |
| Lean-Beweisweg | Fallabdeckung und Übersetzung stimmen; zentrale Identitäten nachgerechnet; kein eigener Kernel-Lauf | gelesen, gerechnet |
| Literatureinordnung | Einwand zu Theorem 14 verdient eine präzisere Formulierung; Cai/Sun weist neben der Reichweiteneinschränkung weitere Fehler auf | Originale selbst gelesen, Gegenrechnungen |
| Neuheit | Keine vollständige frühere Lösung gefunden; zwei einschlägige Volltexte fehlen weiterhin | Literaturrecherche |
| Einreichung | Erst Textkorrekturen und dokumentierter grüner Lauf auf dem Einreichungscommit | Empfehlung |

**Kein von mir festgestellter Fehler der eingereichten mathematischen Satzaussage.** Das stärkste Problem ist die Beschreibung der fremden Beweise, nicht die Definition der Vermutung. Eine unabhängige Lean-Bestätigung kann ich nicht geben: `lake` fehlt, der Versuch, die Toolchain zu laden, lief in ein Timeout. Der GitHub-Lauf Nr. 386 für den angegebenen SHA war bei meinem Abruf noch nicht abgeschlossen. Ein positives Urteil über den mathematischen Gehalt ersetzt die Kernelprüfung nicht.

## 1. Befunde nach Schwere

| Nr. | Schwere | Datei und Stelle (genau dieser Commit) | Befund / Reparatur |
|---|---|---|---|
| K1 | wesentlich, Literatur | `palomar-vermutung-15/EXPLAINER.md` 68–75; `formalization.yaml` 61–69, 137–143 | Der Einwand zu Theorem 14 ist in seiner derzeitigen Begründung zu pauschal. (H4) verlangt wörtlich ein gemeinsames C(t) für alle Anfangspunkte in K. Der Beweis erstellt dagegen zeilenweise Schranken längs eines Verlaufs. Die bekannte Gegenrechnung gegen getrennt negative Zeilenmittel widerlegt die schwache Lesart, nicht automatisch das streng uniform formulierte Kriterium. Siehe §4.1 unten. |
| K2 | wesentlich, Literatur | `EXPLAINER.md` 79–82; `formalization.yaml` 98–101; `CHECKLISTE.md` 76 | Cai/Sun 2024 sollte nicht als gültiger Beweis auch nur des gesamten angegebenen gesättigten Falls ohne Immunitätsverlust bezeichnet werden. Die gedruckte Schwelle lässt einen Impffaktor vermissen; zudem ist ein angeblich konstanter Lyapunov-Koeffizient zustandsabhängig. Siehe §4.2. |
| K3 | mittel, Geltungsbereich | `EXPLAINER.md` 96–98 | „If the infection is present at the start“ reicht nicht: A=0, I>0, βI=0 bleibt A(t)=0. Reparatur: positiv werden S,A,I nach einem im Sinne von `Rates.Infectious` infektiösen Start, unter R0>1. Im eigentlichen Satz und in den Zeilen 46–47 steht die korrekte Einschränkung schon. |
| K4 | mittel, Randfall | `ChallengeSAIRS.lean` 30–32, 112–119; `formalization.yaml` 20–23, 205–212; `EXPLAINER.md` 37–39 | Die Aussage, die Bedingungen nähmen der Vermutung nichts weg, ist im regulären Bereich sinnvoll, aber nicht pauschal für eine beliebig fortgesetzte R0-Definition bei verschwindenden Nennern. Präziser: Der Satz umfasst alle nichtnegativen Raten mit α>0 und δI+μ>0, für die die ursprüngliche Formel (5) regulär R0>1 liefert. Bei γ=ν=μ=0 ist diese Formel undefiniert und Lean setzt R0=0. Der Sonderfall ist im Metadatenabschnitt fidelity korrekt genannt. |
| K5 | gering, Geltungsbereich | `EXPLAINER.md` 138–139; `formalization.yaml` 168–169; `ChallengeSAIRS.lean` 63–64; `verallgemeinerung/vermutung-15-ganz/SATZ.md` 271; `...-ganz-lean/LEAN.md` 39 | R0≤1 ist nicht insgesamt ausgeschlossen: solutions gilt für alle R0. Nur die Schwellen-/Stabilitätsaussage oberhalb 1 behandelt diesen Fall nicht. In SATZ 271 ist der Konvergenzteil leer, nicht die Gesamtaussage. |
| K6 | gering, präzisere Definition | `...-ganz-lean/LEAN.md` 28 | „Zulässig“ verlangt nicht nur Nichtnegativität, sondern auch Summe 1 (implizit aus Zeile 9). In Challenge 158–159 richtig. |
| K7 | gering, Beweisweg-Dokumentation | `...-ganz-lean/BEWEIS.md` 17–19 und 31 | Die zweite/dritte Verzweigung ist als „andernfalls“ zu lesen. `cap` setzt den Ausdruck u/s bei s=0 stetig fort; bei positivem s entspricht er der Maximalformel. Die Lean-Fallunterscheidung ist korrekt. Zeile 31: „sonst“ bezieht sich auf Verletzung von TiltBound 0 und die gesamte anschließende Disjunktion. |
| K8 | gering, Einreichung | `formalization.yaml` 219; `EXPLAINER.md` 153; `CHECKLISTE.md` 64–70 | Stand der Gegenlese, genaue gelesene Fassungen, ungeprüfte fremde Quellen und CI-Status vor dem Merge aktualisieren. Die Formulierung, kein Modell einer anderen Familie habe die Einreichung gelesen, stimmt nach dieser Gegenlese nicht mehr. Keine Aussage über einen eigenen Lean-Lauf ergänzen, den ich nicht durchgeführt habe. |

K1/K2 sind keine Widerlegung der SAIRS-Vermutung und keine Beanstandung der neuen Stabilitätskonstruktion. Die wissenschaftlich sauberste Einreichung kann Theorem 14 als *publizierte Aussage* erfassen, den Beweiseinwand separat belegen und die Neuheit weiterhin offen lassen.

## 2. Challenge gegen das Original (vollständige Bedeutungsprüfung)

Quellen: [arXiv 2109.05122](https://arxiv.org/abs/2109.05122) und [veröffentlichte Version, Nonlinear Analysis: Real World Applications 65 (2022), 103501 (Volltext)](https://pure.tudelft.nl/ws/portalfiles/portal/104392022/1_s2.0_S1468121821001942_main.pdf). Beide Fassungen gelesen; für die Behauptung über Theorem 14 ist die gedruckte Version wichtig. Das Original nennt Conjecture 15 für das relative Innere des Simplex, nicht das (leere) Innere im ambienten vierdimensionalen Raum.

### 2.1 Definitionen

| ChallengeSAIRS.lean | Bedeutung und Prüfung |
|---|---|
| 79–95 `Rates` | Acht reelle Raten: βA, βI für Ansteckung, α für A→I, δA, δI Genesung, γ Immunitätsverlust, ν Impfung, μ gleiche natürliche Sterbe- und Geburtenrate. Genau eine Population. |
| 101–110 `Valid` | α>0, δI+μ>0, alle übrigen sieben (einschließlich der beiden Summanden δI, μ) nichtnegativ. Keine Bedingung βA<δI, δA≥δI, γ>0, ν>0 oder μ>0. |
| 117–119 `R0` | Formel (5): erwartete Neuinfektionen einer Neuinfektion über beide Stufen, multipliziert mit dem empfänglichen Anteil im krankheitsfreien Zustand. Unter Valid ist nur der Nenner ν+γ+μ potenziell null; siehe K4. |
| 123–135 `dS,dA,dI,dR` | Genau Gleichung (1) des Originals, mit denselben Vorzeichen, auch Geburtenterm μ, Impfung −νS und +νS, Verlust der Immunität +γR und −γR. |
| 139–144 `Solves` | Alle vier reellen Funktionen haben auf [0,∞) die vorgeschriebenen Ableitungen, bei 0 rechtsseitig. Keine Forderung an negative Zeiten. Keine eingebaute Konvergenz. |
| 147–148 `IsEquilibrium` | Alle vier RHS verschwinden. Kein versteckter Stabilitätsbegriff. |
| 152–153 `Infectious` | A>0 oder I>0 und βI>0. Bei R0>1 und βA=0 muss βI>0 sein, dann erreicht A wegen α>0 die infektiöse Stufe. Die Ausnahme I>0, A=0, βI=0 muss tatsächlich aus Attraktion ausgeschlossen sein. |
| 158–159 `Admissible` | Simplex, alle vier nichtnegative Anteile, Summe 1. |
| 165–168 `Stable` | Für jedes ε>0 existiert ein η>0, so dass **jede** Lösung aus einem zulässigen η-nahen Start für alle t≥0 koordinatenweise ε-nah bleibt. Das ist Lyapunov-Stabilität relativ zum Simplex, äquivalent zur Normformulierung. |
| 172–174 `Attracts` | Alle Lösungen aus **allen** zulässigen infektiösen Starts konvergieren koordinatenweise; keine Einschränkung, schon in einer kleinen Umgebung zu sein. |

### 2.2 Beide Sätze

**solutions (182–187).** Unter Valid und beliebiger zulässiger Anfangsbelegung existiert eine globale vorwärts gerichtete Lösung. Alle vier Koordinaten bleiben zulässig. Jede andere Lösung des ODE-Systems mit denselben Anfangskoordinaten stimmt ab t=0 überein, auch wenn sie nicht a priori als zulässig vorausgesetzt wird.

**conjecture15 (197–204).** Unter Valid und R0>1 gibt es ein zulässiges Gleichgewicht. S*, A*, I* sind strikt positiv; R* ist strikt positiv, sobald mindestens eine Rate δA, δI, ν positiv ist. Unter allen zulässigen Gleichgewichten mit A≠0 oder I≠0 ist es das einzige. Es ist Lyapunov-stabil, und alle Verläufe aus Infectious-Starts ziehen dorthin. Insbesondere sind **alle** inneren Starts des Originalsimplex erfasst. Existenz ist nicht Voraussetzung der Vermutung; solutions beweist sie getrennt.

Die Lean-Aussage ist stärker als die Konvergenzbehauptung im relativen Inneren, soweit der Parameterbereich regulär ist. Keine triviale Aussage durch leere Startmenge: für jedes Ratenpaket mit R0>1 existieren z.B. die inneren Starts (1/4,1/4,1/4,1/4).

### 2.3 Eigene Gleichgewichtsrechnung

Schreibe in den **Buchstaben des Originals**

```
r = α+δA+μ, t = δI+μ, h = γ+μ,
b = βA+αβI/t, S0 = h/(h+ν).
```

Unter Valid und R0>1 sind r,t,h,b,h+ν sämtlich positiv; R0=b S0/r. Also

```
S* = r/b < S0,
A* = (h+ν)(S0−S*)/[r+γ(1+α/t)],
I* = α A*/t,
R* = (δA A*+δI I*+ν S*)/h.
```

Exakt symbolisch geprüft: alle vier rechten Seiten und die Normierungsabweichung verschwinden. Alle infizierten Gleichgewichte müssen diese Werte haben: wäre A*=0, ergäbe I'=0 wegen t>0 auch I*=0. Sonst bestimmt A'=0 S*, I'=0 bestimmt I*/A*, R'=0 bestimmt R*; Summe 1 bzw. S'=0 bestimmt A*. Die Positivitäts- und Eindeutigkeitsaussage ist also nicht nur plausibel, sondern elementar nachprüfbar.

Zwei Randfälle:

* δA=δI=ν=0, α=γ=μ=1, βA=βI=4: R0=4; (S*,A*,I*,R*)=(1/4,3/8,3/8,0). Das widerlegt die undifferenzierte Behauptung aus Lemma 7/9, das infizierte Gleichgewicht liege stets im Inneren, wenn Nullraten zugelassen werden. Die neue Aussage vermeidet das.
* βI=0, A(0)=0, I(0)>0: A(t)=0 identisch und I(t)=I(0) exp(−t·t_rate). Auch bei R0>1 keine Attraktion zum endemischen Gleichgewicht. Die Challenge schließt genau solche nicht mehr infektiösen Starts aus. Der Abstract ist an dieser Stelle richtig; nur die Vorbereitung im Explainer muss angepasst werden.

Bei γ=μ=0, ν>0 ist R0=0. Bei γ=μ=ν=0 wird die Formel (5) unbestimmt; Lean totalisiert Division. Man kann nicht einfach S0=1 hineindefinieren: ohne Geburt, Immunitätsverlust und Impfung gibt es im Allgemeinen mehrere krankheitsfreie Zustände. Diese Entartung sollte ausdrücklich so abgegrenzt werden. α=0 führt bei δI+μ>0 zu I*=0; das schließt den ursprünglich geforderten zweistufig positiven endemischen Zustand aus.

Das Beispiel im Abstract/Explainer ist nachgerechnet: R0=40300/28237. Es erfüllt γ>0, βA≠βI und βA>δI und ist somit außerhalb aller drei früher genannten Teilfälle.

## 3. Beweise und tatsächliche Beweiswege

### 3.1 Schnittstelle in der Lösungsdatei

`SolutionSAIRS.lean` 136–147: Umrechnung des R0 in die Bibliothek, unter positiver Schwelle gerade die nötigen Nenner. 152–171: N=S+A+I+R erfüllt N'=μ(1−N), daher N≡1 ab N(0)=1. Dies habe ich symbolisch nachgerechnet. 174–196: Die Übersetzung in die drei freien Koordinaten und zurück benutzt diese Identität, keine Positivitätsannahme an einen konkurrierenden Verlauf. 208–226: Lösungen und Eindeutigkeit werden übersetzt; 228–293: Existenz des endemischen Zustands, Positivität, algebraische Eindeutigkeit der infizierten Gleichgewichte (auch wenn die zweite Stufe nicht überträgt), nicht nur Eindeutigkeit unter ursprünglich infektiösen Starts. 294 ff.: Stabilität und Attraktion werden in alle vier Koordinaten übertragen. Der zugrunde liegende Satz ist `SIRS.VaccinatedStages.conjecture15` in Main.lean 394. Keine neue Modellannahme durch die Buchstabenumstellung (κ=δA des Originals, γ=δI, δ=Immunitätsverlust).

**Status:** Übersetzungsweg und Aussagen geprüft, Beweisterme gelesen; nicht mit Kernel ausgeführt.

### 3.2 Handbeweis `verallgemeinerung/vermutung-15-ganz/SATZ.md`

| Abschnitt | Ergebnis meiner Gegenlese |
|---|---|
| §1, 11–33 | Fünf Fälle sind abschließend: keine nachträgliche Zusatzannahme an ν, β oder Gleichgewichtsanteile außer den dort benannten Fallgrenzen. Die älteren Teilresultate für κ≥γ und ν≤κ stammen aus [P] und dem Impfungstext; die vollständige historische Kette bis PR46 habe ich nicht unabhängig neu abgeleitet. |
| §2, 34–55 | Normierung richtig. Für δ>0 skaliert man x,a,y mit λ=δ/(δ+μ), addiert μ zu Genesungs- und Impfraten und dividiert β durch λ. Einheitenwahl Γ=1 und a*+y*=1 liefert rγ=m, ra*=1. Geschlossene Bilanz im neuen Maßstab: x'=A(X0−x)−δ(a+y)−J. Das ist keine Annahme μ=0 an das ursprüngliche Modell. |
| §2, (2) | Beide Mischungs-Gains exakt selbst aus der relativen Entropie differenziert, in der unabhängigen Datei pruefer.py. Sie sind affin in der Mischungsgröße q, so dass die Endpunkte q=0,1 reichen, aber nur mit derselben ψ. |
| §3, 59–88 | Quadratische Maximierung in Y und das Scheibenkriterium sowie die Vorzeichenabschätzungen passen. Bei s=0 ist die Handformel u/s nicht definiert, doch nach dem positiven Eintritt (und für lokale Stabilität um S*>0) wird sie nicht dort verwendet. |
| §4, 90 ff. | Aufteilung ν≥1 und die weiteren P-/ν-Grenzen gelesen, die rationalen Bernstein-Zertifikate nachgelaufen. Kein Vorzeichenwechsel oder ausgelassenes Intervall in den überprüften Teilungen. |
| §5, ν<1 | Kippbedingung/kleine P-Bereiche gelesen; in den neu verwendeten Lean-Varianten separat nachgerechnet. Der Handbeweis benutzt zum Teil stärkere bzw. anders gewonnene Ungleichungen. Nicht jede lange Dezimalabschätzung über T,y₁,τ,b₂ unabhängig in eine formale rationale Ableitung umgesetzt. |
| §6, 234–260 | Vollständig algebraisch überprüft: lebenslange Immunität zwingt μ>0 bei einer regulären Schwelle R0>1. 0≤q≤1. Ableitung (250) ist exakt; die AM-GM-Klammer hat Produkt 1, und Gleichheit erzwingt im invarianten Teil s=1. Der Fall q=0 wird über die stabile lineare I-Gleichung korrekt ergänzt. |
| §7, 264–285 | Die alte Beschreibung, welche Module noch fehlen, ist ein Arbeitsstand, kein Defizit der aktuellen Challenge; die aktuelle Fassung hat den kürzeren Lean-Weg. Präzisierung K5. |

Die endliche Eintrittszeit unter S0, die in [P] §3, Z.55 und Dynamics.lean benutzt wird, ist plausibel und habe ich strukturell geprüft: bliebe S>S0 für alle späteren Zeiten, so wächst das lineare infektionsbezogene Funktional L mindestens proportional zu A. Da die Verläufe beschränkt sind, folgt Integrabilität und, mit beschränkten Ableitungen, A→0, I→0; das widerspricht L>0 und seiner Monotonie. Ein bloßer asymptotischer Eintritt wäre nicht ausreichend; die Rechnung liefert den benötigten endlichen Eintritt.

Der Schluss [P] §6 / SATZ §2 Z.54: log-Terme verhindern das Abfallen der einschlägigen infizierten Anteile auf null, Integrale und stabile lineare Filter bleiben beschränkt. Abklingende Fehler sind integrierbar, daher lässt sich der Lyapunov-Abstieg in der Limesmenge anwenden. Wenn S=S* identisch auf einem vollständigen beschränkten Grenzverlauf, dann verschwinden die beiden anderen Abweichungen wegen der stabilen linearen Dynamik. Für q=0 ist I durch den positiven Zufluss aus A und die lineare Filtergleichung getrennt zu behandeln. Die lokale Stabilitätsrechnung im Impfungstext §6, 224–233 habe ich für eine Population überprüft: Realteil von H auf der imaginären Achse positiv, positiver Realteil auch rechts der Achse, dann Widerspruch per maximalem normiertem A-Koeffizienten. Kein zusätzlicher R0- oder Impfratenparameter.

**Rationaler Prüfer:** `verallgemeinerung/vermutung-15-ganz/certify.py` lief in der vorliegenden Fassung mit Code 0. Die sechs Positivitätsaufgaben ergeben (1053,2699,17,1,1,1) Boxen; beide negativen Kontrollen blieben wie im mitgelieferten Referenzlauf ohne Zertifikat. Ich habe das Bernstein-Prinzip und den strengen Rand der einschlägigen Ungleichungen geprüft, nicht jede Implementierungszeile dieses fremden Programms erneut zertifiziert.

### 3.3 Lean-Weg `...-ganz-lean/BEWEIS.md` und `LEAN.md`

Die zentrale Architektur ist richtig beschrieben: `Main.lean` 34–82 löst zuerst δ=0, dann κ≥γ oder κ<γ in den bereits mit Geburten versehenen Raten. Im zweiten Zweig Normalisierung und ν≥Γ bzw. ν<Γ. `Normal.lean` 25–29, 82 ff.: zwei Gewinne unter gemeinsamer ψ und positivem Speicher, nicht bloß eine nominell abnehmende Funktion. Der vollständige Formalismus lässt s=0 als Randwert der **algebraischen** Ungleichungen zu, e,v>0; im zeitlichen Beweis treten positive e,v ein. Keiner der beiden Endpunkt-Gains verlangt eine positive Ansteckungsrate aus beiden Stadien.

* **QuickFast:** habe die Speicherform S=Z²/2+bZV+b(ν−κ)V²/(2m) selbst differenziert. Mit Z'=BV+(ν−κ)X−(κ+δ)Z und V'=−m(X+Z+V) stimmt −S' genau mit BEWEIS 13 überein. Positivität folgt aus b m≤ν−κ. Small/low/large in QuickFast 158, 186, 232 sind die in BEWEIS genannten Alternativen, ohne Lücke.
* **QuickSlow:** TiltBound in QuickSlowStorage 32–35 entspricht exakt BEWEIS 25; die beiden d=0-Fälle, kleine P/T-Bereiche und der Rest sind in QuickSlow 243–264 vollständig. Aus P≤7/6 und ¬Small folgt T>12, daher ist d=7/18 zulässig; aus 7/6<P≤4/3 folgt T>6, also d=4/9; für P>4/3 genügt d=1/2. Der Nebenpreis 3d≤P+1/6 ist in jedem Zweig erfüllt. Die verwendeten Polynome stehen als exakte Rechnungen in den Lean-Dateien und benötigen nicht das Python-Resultat.
* Stabilität ist in Main.lean 318–381 ausdrücklich separat von Konvergenz gezeigt. Die Hauptaussage kombiniert beides. Keine Definition, die lediglich Stabilität mit Attraktion gleichsetzt.

**Eigener Prüfer**, getrennt von den Repo-Programmen: symbolische Gleichgewichts- und Summenbilanz, beide Gains, Ableitung bei lebenslanger Immunität, QuickFast-Speicheridentität und R0-Beispiel exakt. Außerdem 120.000 deterministisch erzeugte numerische Tests der neuen QuickFast-/QuickSlow-Gains über positive e,v und 0≤s≤1+P (einschließlich sehr großer Abweichungen vom physischen Zustandsraum), in jeder der neun Fallvarianten. Keine Verletzung bei relativer Toleranz 10⁻⁸, maximaler Rundungsrest 1,06·10⁻¹⁶. Im Zweig small wurde der zusätzliche strikt negative ε-Term weggelassen und nur die schwächere Ungleichung geprüft. **Die Zufallsstichprobe ist kein Beweis** der Ungleichungen und ersetzt keine Lean-Rechnung. Der Handbeweis und der Lean-Beweis sind nicht identisch; ein Erfolg des einen Tests bestätigt nicht automatisch jede Abschätzung des anderen.

## 4. Fremde Literatur

### 4.1 Ottaviano–Sensi–Sottile und Lu–Lu

| Original | Befund |
|---|---|
| Theorem 11 (gedruckt S.11, §4.1.1) | δ=0 in Repo-Buchstaben, also γ=0 im Original. R0>1, Stabilität im Inneren. Der Originalbeweis wählt positive Gewichte mit βI im Nenner; βI=0 muss ggf. gesondert behandelt werden. Der neue Beweis tut das. |
| Theorem 12 (gedruckt S.13, §4.1.2) | βA=βI, δA=δI, dann die geschlossene Gleichung für M=A+I. Richtig wiedergegeben. |
| Theorem 14 (gedruckt S.13–15) | R0>1, βA<δI, Stabilität im relativen Inneren. Richtig als publizierte Aussage eingeordnet. |
| Conjecture 15 (gedruckt S.15) | Keine weitere Ratenrelation im Wortlaut. Die neue Challenge umfasst die Aussage bei den explizit genannten regularisierenden Voraussetzungen. |

**Einwand genauer als bisher:** Ich habe auch [Lu und Lu, 2017, DOI 10.1016/j.nonrwa.2016.12.005 (Volltextkopie)](https://www.academia.edu/127954881/Geometric_approach_to_global_asymptotic_stability_for_the_SEIRS_models_in_epidemiology), insbesondere (H5a), Satz 2.4, (2.22)–(2.27) und Satz 2.6 gelesen. Die Zeitschriftenfassung von Ottaviano et al. enthält denselben fraglichen Schritt, nicht die Reparatur durch ein Zeitmittel des **Maximums** aller Zeilen.

Dass getrennt negative Mittel einer Zeilensummenabschätzung nicht reichen, lässt sich an einem sehr kleinen eigenen Beispiel sehen. Wechsle periodisch nach je einer Zeiteinheit zwischen

```
B1 = [-10  7; 0  2],   B2 = [2  0; 7  -10].
```

Die Zeilensummen sind (−3,2) bzw. (2,−3), daher beide Mittel −1/2. Für nichtnegative Anfangswerte bewirkt die erste Phase w1(1)≥c w2(0), c=7(exp(2)−exp(−10))/12>1. Die zweite Phase ist die gespiegelte erste und liefert w2(2)≥c²w2(0). Also wächst eine Lösung über die Perioden; die negative Zeilenmittelbedingung verhindert das nicht. Die strikten Ungleichungen bleiben bei hinreichend kleiner Glättung der Umschaltzeiten erhalten.

Im Lu-Beweis (2.22) wird der momentan dominierende ungewichtete Betrag ausgewählt und mit einem von der Komponente abhängigen Faktor multipliziert. Bei einem Wechsel des dominierenden Index können diese Faktoren verschieden sein. Unterhalbstetigkeit des so gewählten Wertes genügt nicht für die behauptete Dini-Ableitung in (2.24): an einem Rechtswechsel von kleinem zu großem Faktor kann der rechtsseitige Differenzenquotient nach +∞ gehen. Das ist genau die Stelle, an der der Nachweis einer Schranke für eine **einzelne** Lösung über das Umschalten hinweg nicht trägt.

**Wichtig: Quantoren.** In Lu (H5a) und im Anhang von Ottaviano et al. (H4), S.23, steht ein C(t), das alle x(0)∈K gleichzeitig abschätzt. Das ist stärker als die bloße zeilenweise Abschätzung separat auf jedem Verlauf. Bei einer autonomen Dynamik auf einer invarianten kompakten Menge kann die uniforme Bedingung wegen der Verschiebung von Anfangsphasen eine erhebliche Zusatzinformation enthalten. Mein periodisch geschaltetes Beispiel zeigt nicht, dass die original formulierte uniforme autonome Aussage jedenfalls falsch ist. **Aber** Ottaviano et al. setzen in S.15 ihr C gerade aus den vier Verlaufsschranken mit verschiedenen Logarithmusableitungen zusammen. Sie weisen nur deren einzelne negative Zeitmittel nach, kein gemeinsames C für alle Startpunkte. Damit bleibt der Anwendungsschritt ungesichert.

Kleine zusätzliche Korrekturen in der gedruckten Rechnung: (32) S.14 schreibt im Term aus der Gleichung für R zweimal δI I, obwohl einer davon δA A sein muss. Die zweite Zeile der Matrix hat wegen P₂₂=cI die Logarithmusableitung I'/I, nicht c I'/I. Letzteres steht im Zeilenabschätzungstext mit c. Beides lässt sich durch direktes Ableiten korrigieren; das rettet jedoch nicht den Wechsel der entscheidenden Zeilen. Ferner setzt die Wahl von c in (0,1) voraus, dass εβI+ν>0; am Rand βI=ν=0 steht dieser Weg nicht zur Verfügung.

**Empfohlener englischer Ersatz für den Einwand in den Metadaten:**

> We checked both the preprint and the published article, as well as the original criterion in Lu and Lu (2017). The application of (H4) in Theorem 14 appears incomplete: the proof establishes separate negative row averages along a trajectory, but does not establish a common majorant valid for all initial points as required by the literal formulation of (H4). Negative row averages alone do not ensure decay for a time-dependent linear system. The objection is to the proof, not to the theorem; our proof does not use this criterion.

Den Lu-Text jetzt als Volltextkopie aufführen, nicht als ungelesen. Lu/Lu §3, Theorem 3.3 ist eine frühere behauptete Teilabdeckung (SEIRS, ohne Impfung und mit nichtinfektiöser Latentstufe, unter dortigen Hypothesen); die zitierte geometrische Methode ist dieselbe und deshalb nicht als vorbehaltlos unabhängig verifizierter Beweis zu bezeichnen.

### 4.2 Cai und Sun (2024), chinesischer Volltext

[Pure Mathematics 14 (2024), 92–103, DOI 10.12677/pm.2024.145165 (PDF)](https://pdf.hanspub.org/pm2024145_121252396.pdf). Eigenständig gelesen: §4.2, S.99, vereinfacht das Modell mit γ=0 und stellt (7) auf. Theorem 3 verweist irreführend auf das frühere Modell (3), und sein Beweis benutzt tatsächlich (7). Das bestätigt die Reichweiteneinschränkung des Repo-Texts.

Zwei neue Probleme:

* **Schwelle, S.99 vor Theorem 3.** Die dortige R0-Formel enthält den empfänglichen Anteil μ/(μ+ν) nicht, obwohl γ=0 und Impfung beibehalten werden. Beispiel μ=α=δA=δI=1/10, ν=3/10, βA0=βI0=2/5, c=1. Die gedruckte Formel gibt R0=2, die richtige linearisierte Schwelle 1/2. Ein infiziertes Gleichgewicht ist unmöglich: I=A/2, A'=0 erfordert S≥(3/10)/(3/5)=1/2 (Sättigung kann den Ansteckungsdruck nur reduzieren), S'=0 bei γ=0 verlangt S≤μ/(μ+ν)=1/4. Der Schwellenanspruch ist in dieser gedruckten Form falsch, soweit diese normalen positiven Parameter zugelassen sind.
* **Lyapunov-Gewicht, S.102.** Der gewählte gemeinsame Koeffizient c₁=c₂ enthält den Ausdruck g(z) mit z=I/I*, also die laufende Zustandsvariable. Die Ableitung behandelt die Koeffizienten als konstant. Ohne weiteren Nachweis bzw. eine Reparatur fehlt der Term aus der Ableitung dieser Gewichte.

Folglich besser „state a stability result in the reduced lifelong-immunity model; the printed proof and threshold require corrections“ als „prove global stability ... only for γ=0“. Kein Beleg einer Vorwegnahme der vollen Conjecture 15. Der Fall dauerhafter Immunität mit bilinearer Ansteckung ist ohnehin durch das Original (Theorem 11 für reguläre positive Raten) bekannt.

### 4.3 Übrige relevante Arbeiten und Zugänglichkeit

| Arbeit | Was ich gesehen habe | Tragweite |
|---|---|---|
| [Essak/Boukanjime 2023](https://doi.org/10.1016/j.nonrwa.2023.103887) | Abstract und abrufbare Verlagsauszüge, kein Volltext | Enthält allgemeinere SAIRS-Gleichungen inklusive Behandlung, krankheitsbedingter Sterblichkeit, Neugeborenenimpfung. Durch Weglassen dieser Mechanismen erhält man das interessierende Modell. Das endemische Stabilitätsergebnis hat nach dem Abstract weitere Bedingungen. Deren genaue Reichweite konnte ich nicht feststellen. βA<γI in sichtbaren Beispielen beweist keine notwendige Voraussetzung des Satzes. Eine teilweise Vorwegnahme bleibt möglich. |
| [Li/Chen/Zhang 2024](https://doi.org/10.1016/j.jmaa.2024.128564) | Abstract, Verlagsauszüge, DOI; kein Volltext | Algebraische Methode zur Lyapunov-Konstruktion in autonomen polynomialen Systemen. Zitiert Ottaviano et al.; die konkreten beiden Modelle im nicht zugänglichen Anwendungsteil kann ich nicht vollständig identifizieren. Weder vollständige Vorwegnahme noch Ausschluss einer solchen festgestellt. |
| [Earn/McCluskey 2025](https://doi.org/10.1073/pnas.2510156122), [Volltext](https://pmc.ncbi.nlm.nih.gov/articles/PMC12704762/) | maßgebliche Modell-/Satzteile gelesen | Allgemeine Klasse mit einheitlicher Empfänglichkeit und permanentem Ausscheiden aus der Empfänglichkeit nach durchlaufener Infektion. Das deckt wichtige Fälle ohne Immunitätsverlust ab, nicht die ganze Vermutung. |
| [El Bechir, Mohamed, Didi, 7.12.2026](https://doi.org/10.3390/math14234516) | relevante Textstelle selbst gelesen | Bezeichnet die volle SAIRS-Frage weiterhin als offen. Kein Beweis der Priorität. |
| [Ottaviano et al., Multi-group, 2023](https://doi.org/10.1002/mma.9303) | relevante Auszüge, keine vollständige neue Gegenlese | Mehrgruppen, zusätzliche hinreichende Voraussetzungen; keine gefundene Lösung der vollen Frage. |
| Nyamoradi/Allali/Ahmad 2026; Goh 1977 | hier nicht neu im Original geprüft | Die Repo-Beschreibungen habe ich gelesen, nicht unabhängig in allen Einzelheiten kontrolliert. |
| Atlas-Lean PR 33137 und 41738 | Angaben in den Metadaten und Checkliste gelesen; keine neue vollständige Prüfung der fremden Lean-Beweise | Teilformalisierungen möglich; vor Einreichung Commit und Merge-Stand nachsehen. Keine Alleinpriorität für Existenz-/Eindeutigkeitsaussagen beanspruchen. |

**Neuheit:** kein früherer Beweis der gesamten Version von Conjecture 15 gefunden. Das ist keine positive Prioritätsbestätigung. Vor allem die zwei nicht zugänglichen Volltexte müssen in der Neuheitsbeschreibung ausdrücklich als verbleibende Unsicherheit stehen. Die jetzige Zurückhaltung des Abstracts dazu ist angemessen.

## 5. Titel, Abstract und Paket

Der Titel in formalization.yaml:7 nennt Modell, Impfung, Vermutungsnummer und Autoren eindeutig; er kann so bleiben. Der erste Absatz 8–12 führt jedoch das Schwellenresultat etwas zu allgemein ein; das R0>1 steht später. Fachlich genauer wäre, es bereits im ersten Satz zu nennen. „Every start with nonnegative fractions“ (25) sollte ausdrücklich auf den Simplex eingeschränkt werden. Die Positivität des endemischen R ist richtig in der Challenge erfasst, sollte aber im Abstract kurz mit Ausnahme genannt werden. Die sorgfältige Einschränkung der Neuheitsbehauptung beibehalten.

**Vorschlag für den mathematischen Kern des Abstracts (Englisch; ergänzend zu Gleichungen und Literaturabsatz):**

We establish global asymptotic stability of the endemic equilibrium above the epidemic threshold in the single-population SAIRS model with vaccination and waning immunity of Ottaviano, Sensi and Sottile (Conjecture 15). All rates are nonnegative, the progression rate is strictly positive, and removal from the second infectious stage has strictly positive total rate. For every initial state in the population simplex there is a unique global forward solution. Whenever the reproduction number defined by the original formula exceeds one, there is a unique endemic equilibrium, Lyapunov stable relative to the simplex and attracting every admissible initial state with a nonzero infection capable of onward transmission. In particular it attracts every interior initial state. The recovered fraction at equilibrium is positive unless all routes into immunity are absent. The proof uses logarithmic Lyapunov terms and quadratic storage functions. [Retain the explicit formalization/CI and qualified prior-work statements after the final check.]

Der comparator nennt genau die zwei verlangten Sätze aus ChallengeSAIRS, die gleichlautenden Statements in SolutionSAIRS sind vorhanden. Challenge importiert nur Mathlib, zwei absichtlich offene Statements. Die produktive Solution und die betrachteten VaccinatedStages-Module enthalten beim Textscan keine zusätzlichen `sorry`, `admit`, `axiom`-Deklarationen oder `native_decide`. Das ist **kein** Nachweis des gesamten Axiomenabschlusses. Zum Einreichen: `lean/comparator-sairs.json`, Projektpfad `lean`, Metadatenpfad `palomar-vermutung-15/formalization.yaml`. Die Checkliste verlangt den endgültigen Main-SHA, nicht das PR-Head, und grünen CI; die Registry-Regeln wurden von mir in dieser Gegenlese nicht nochmals systematisch gegen die öffentliche aktuelle Policy abgeglichen. Der Text behauptet kein unangemessenes neues Problem im Comparator. Das fehlende eigene Lean-Ergebnis ist klar zu benennen und der Check auf dem endgültigen Stand ist Voraussetzung für die behauptete formale Verifikation.

## 6. Prüfprotokoll (Trennung der Belegarten)

**Selbst geprüft:** Originalmodell, R0, alle Definitionen der Challenge, beide Sätze und die Randfälle, Übersetzung und Fallabdeckung der Bibliothek, zentrale algebraische Identitäten und neue Quick-Fallunterscheidung, Gleichgewichtsformel, R0-Beispiel, eigener negativer Zeilenmitteltest, Cai/Sun-Gegenbeispiel, Originalquellen Ottaviano/Sensi/Sottile und Lu/Lu im benannten Umfang. **Selbst ausgeführt:** `certify.py` aus dem Repo und eigener Prüfer; die Ausgaben stehen im Anhang. Der eigene Prüfer enthält Symbolrechnungen und bewusst nicht als Beweis bezeichnete numerische Stichproben.

**Nur gelesen, nicht vollständig neu abgeleitet:** die längeren Handabschätzungen in §§4–5 einschließlich älterer Teilsätze [P] und PR46/56, vollständige Lean-Beweiskette in Mathlib, Teile der Fremdliteratur und die offiziellen Repo-Angaben über Gegenleser und Axiome.

**Nicht geprüft:** vollständige Texte Essak/Boukanjime und Li/Chen/Zhang, alle fremden Lean-Beweise, alle historischen Repo-Abhängigkeiten, aktuelles Palomar-Schema als automatisierter Validator, und Neuheit als abschließende Aussage. Lean selbst nicht ausführbar: `lake build ChallengeSAIRS SolutionSAIRS` endete mit Code 127 (`lake: command not found`); der Toolchain-Abruf war nicht erfolgreich. Die Prüfung umfasst keine Aussage darüber, dass ein epidemiologisches Modell reale Verläufe zuverlässig vorhersagt.

**Empfehlung:** K1–K6 vor Einreichung berichtigen, insbesondere die Literaturformulierung nicht weiter verschärfen, als sie nachgewiesen ist. Eine Einreichung als Lösung der mathematischen Vermutung unter den im Satz ausdrücklich angegebenen regulären Raten ist inhaltlich gerechtfertigt, sobald die formale Prüfung am Einreichungscommit erfolgreich dokumentiert ist. Die Literaturpriorität ist offen.

**Gegenleser:** OpenAI ChatGPT (Dot; genaue Modellversion nicht verifiziert).
