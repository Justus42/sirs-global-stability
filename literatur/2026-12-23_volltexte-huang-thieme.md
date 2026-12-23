# Zwei Volltexte: Huang, Cooke, Castillo-Chavez und Thieme, van den Driessche

Stand 23.12.2026, Claude Opus 5.6. Kein Prüfurteil. „Nicht gefunden“ heißt nicht „neu“.
Beantwortet die Fragen aus `2026-12-22_gruppengroesse.md`, Abschnitt 6, Nummer 1, und aus `2026-12-22_ohne-ordnung.md` (Pull Request 104), Abschnitt 5, Nummer 1. Wo diese Notizen abweichen, gilt für die beiden Arbeiten der Text hier.
Verglichen mit `verallgemeinerung/gruppengroesse/SATZ.md` (auf `main`) und `verallgemeinerung/ohne-ordnung/SATZ.md` im Stand `633bc68` (Pull Request 102). Status beider Texte: behauptet.
**Gegenlese:** Eine andere Sitzung (gleiches Modell) hat den Stand `8ae0ba9` geprüft und bestanden, Bericht `pruefungen/pr-111.md` (Pull Request 112). Die fünf kleinen Befunde sind danach eingearbeitet.
`ohne-ordnung/SATZ.md` und `2026-12-22_ohne-ordnung.md` liegen erst nach dem Merge von Pull Request 102 und 104 auf `main`.

Zeichen: [V] Volltext gelesen, [Z] nur aus anderen Arbeiten bekannt, [E] eigene, ungeprüfte Überlegung oder Rechnung. Beide PDFs hat Justus beigesteuert, sie liegen nicht im Repo. Die Beweise dort habe ich gelesen, aber nicht nachgerechnet.

## 1. Antwort

**Kein Widerspruch zu unseren Aussagen.**

| Unser Ergebnis | In den zwei Arbeiten enthalten? |
|---|---|
| Gruppengröße, Beispiel B: zwei endemische Gleichgewichte bei R0 < 1 | **Ja, im Grundsatz**, in einem Modell ohne Immune (Huang u. a., Corollary 7.6 mit Beispiel) |
| Beispiel T: drei Gleichgewichte bei R0 > 1 | **Nein.** Für R0 > 1 zeigen sie nur, dass es mindestens eines gibt |
| Beispiel W: einziges Gleichgewicht, instabil, Wellen | **Nein.** Keine Hopf-Verzweigung, keine periodischen Verläufe in ihrem Mehrgruppenmodell |
| Satz 1, 3 und 4 zur Gruppengröße | **Nein** |
| Ohne Ordnung, Satz 1 bis 3 auf Netzen | **Nein.** Thieme und van den Driessche behandeln eine Bevölkerung und setzen die Ordnung μS ≤ μI, μS ≤ μR voraus |
| Methode dort (Passivität) | **Der Kern ist bekannt.** Theorem 3.1 bei Thieme und van den Driessche ist dieselbe Art Bedingung, für eine Bevölkerung |

**Nebenbei gefunden [E], wichtig für Pull Request 102:** Mit der älteren Methode scheint für **eine** Stadt bei R0 > 1 die volle Aussage ohne (K), ohne (B) und ohne Schranke an die Impfung zu folgen. Der kurze Beweis steht in Abschnitt 4. Status: **behauptet**, von einer anderen Sitzung geprüft.

## 2. Huang, Cooke, Castillo-Chavez [V]

„Stability and bifurcation for a multiple group model for the dynamics of HIV/AIDS transmission“, Cornell-Bericht BU-1071-M, später SIAM J. Appl. Math. 52 (1992), 835–854, doi 10.1137/0152047. Gelesen ist der Bericht. Die Druckfassung kann abweichen.

**Modell (S. 7).** n Gruppen, nur Empfängliche S_i und Infizierte I_i. Wer AIDS entwickelt, scheidet aus und mischt sich nicht mehr. Die Mischung geht nach Gruppengröße, mit einem festen Anteil von Kontakten innerhalb der eigenen Gruppe. Eine Sterberate μ für alle Gruppen, Übergangsraten σ_iμ je Gruppe, allgemeine Koeffizienten l_ij.
[E] Das entspricht dem Modell bei uns ohne Genesung (γ = 0), mit α_i = σ_iμ und gleichem d, aber mit allgemeinerer Übertragung.

**Was gezeigt wird.** μ ist der Parameter, μ < μ₀ entspricht R0 > 1.

- Theorem 5.2 und 6.3: Bei μ₀ zweigt ein endemisches Gleichgewicht ab. Das Vorzeichen einer Zahl h(μ₀) entscheidet die Richtung. Bei h > 0 liegt es bei R0 > 1 und ist nahe der Schwelle lokal stabil. Bei h < 0 liegt es bei R0 < 1 und ist instabil.
- Corollary 7.6: Für jedes R0 > 1 gibt es **mindestens ein** endemisches Gleichgewicht. Ist h(μ₀) < 0, dann gibt es knapp **unter** R0 = 1 mindestens zwei.
- Remark 2 (S. 23): Mit einer Gruppe ist das Gleichgewicht eindeutig und zieht alles an. Für zwei Gruppen steht ein Zahlenbeispiel mit h < 0 da. Es benutzt bevorzugte Kontakte und unsymmetrische Übertragung.
- Diskussion (S. 24): Dass das zweite der beiden Gleichgewichte stabil ist, wird dort nur **vermutet**. Bewiesen ist die Instabilität des abzweigenden nahe der Schwelle.
- Einleitung: Sind die meisten Parameter in allen Gruppen gleich, gibt es keine mehreren Gleichgewichte. Der Beweis ist nur erwähnt.

**Antwort auf die Fragen.**

- *Ein einziges, instabiles Gleichgewicht oder periodische Verläufe?* Nein. Schwingungen kommen nur an einer Stelle vor (S. 4 und 5), mit Verweis auf andere Arbeiten: Dort entstehen sie, weil die Ansteckungsfähigkeit vom Alter der Infektion abhängt. Das ist ein anderer Mechanismus als bei W.
- *Mehrere Gleichgewichte bei R0 > 1?* Weder gezeigt noch behauptet, auch nicht ausgeschlossen.
- *Bei Mischung nur nach Gruppengröße?* Das wird im Text behauptet, das Beispiel dazu steht aber nicht hier. Sie verweisen auf Castillo-Chavez, Cooke, Huang, Levin, Appl. Math. Lett. 2 (1989), 327–331 [Z].

**Nachgerechnet [E], Gleitkomma.** Ihr Beispiel braucht ein sehr kleines ε. Nach ihrer Formel (7.7) ist h < 0 nur für ε unter etwa 0,0102.

| ε | μ (Schwelle bei 1) | endemische Gleichgewichte |
|---|---|---|
| 0,001 | 1,0002 und 1,001 | zwei, eines instabil und eines stabil |
| 0,001 | 1,003 und 1,01 | keines gefunden |
| 0,001 | 0,9 bis 0,999 | eines gefunden, stabil |
| 0,003 | 1,0002 | zwei, eines instabil und eines stabil |
| 0,01 | 1,001 bis 1,02 | keines gefunden |

Das Beispiel stimmt also, der Bereich ist aber sehr schmal. Die Nullstellensuche startete an 400 bis 600 zufälligen Punkten, „keines gefunden“ ist kein Beweis.

**Verträglichkeit mit unseren Sätzen.** Wir behaupten für zwei Gruppen bei R0 > 1 und Mischung nur nach Gruppengröße genau ein Gleichgewicht. Ihr Beispiel hat zwei Gleichgewichte bei R0 < 1 und eine andere Mischung, widerspricht also nicht.
Ihre Bemerkung über gleiche Parameter passt zu Satz 6 in `gruppengroesse-todesraten/SATZ.md`. [E] Dieser Satz ist damit für den Teil „eindeutig“ im Grundsatz vorbereitet, in einem Modell ohne Genesung und ohne ausgeführten Beweis.

## 3. Thieme, van den Driessche [V]

„Global stability in cyclic epidemic models with disease fatalities“, Fields Inst. Commun. 21 (1999), 459–472, doi 10.1090/fic/021/38. Gelesen ist die Autorenfassung rev17f.

**Modell.** Eine Bevölkerung, Ansteckung κSI ohne Sättigung, keine Impfung. Die Dauer der Immunität ist beliebig verteilt.

**Bedingung an Todesfälle.** Alle sterben mit Rate μ > 0. Infizierte und Immune können **zusätzlich** an der Krankheit sterben, diese Raten sind ≥ 0. Die Ordnung μS ≤ μI, μS ≤ μR ist also eingebaut. Langsameres Sterben kommt nicht vor.

**Ergebnisse.** R0 ≤ 1: Aussterben. R0 > 1:

- Theorem 3.1: Das endemische Gleichgewicht ist global stabil, wenn eine Ungleichung für den Realteil der Laplace-Transformierten auf der imaginären Achse gilt. Sie stützen sich auf Stech und Williams 1981 und einen Satz von Londen 1975. Wird die Ungleichung echt verletzt, gibt es eine Ansteckungsrate mit instabilem Gleichgewicht.
- Corollary 4.1: Bei exponentiell verteilter Immunitätsdauer, also dem gewöhnlichen SIRS-Modell, gilt sie immer.
- Theorem 5.1 (eine Stufe, dann mehrere parallele) und Theorem 6.1 (zwei Stufen nacheinander, dazu bleibende Immunität): global stabil ohne Zusatzbedingung.

**Wie nah ist das an Abschnitt 2 von Pull Request 102?** Sehr nah in der Idee. Dort wie hier wird die Antwort der Empfänglichen als linearer Filter geschrieben, und dessen Realteil muss positiv sein. Genau das ist Passivität. Unterschiede:

| | Thieme, van den Driessche | Pull Request 102 |
|---|---|---|
| Eingang des Filters | Zahl der Infizierten y | Zahl der Neuansteckungen J = xF |
| Bevölkerungen | eine | Netz, zusammengesetzt über die Volterra-Funktion |
| Sterberaten | Infizierte und Immune mindestens so schnell wie Empfängliche | beliebig positiv |
| Impfung, Sättigung | nein | ja |
| Immunitätsdauer | beliebig verteilt | exponentiell |

Nicht enthalten ist in der Arbeit also alles, was mehrere Städte, Sättigung, Impfung oder langsameres Sterben betrifft. Die Autoren schreiben, dass ihr Verfahren bei mehreren Stadien der Infektion oder einer Latenzzeit versagt.

Die Angaben zu dieser Arbeit in `immunstufen/SATZ.md`, `todesfaelle-anteil/SATZ.md` und `palomar/EXPLAINER.md` (Theorem 5.1 und 6.1, eine Bevölkerung, mit Geburten) passen zum Text.

## 4. Eine Stadt ohne jede Ordnung

Status: **behauptet**. Beweis von Hand, nicht in Lean, von einer anderen Sitzung des gleichen Modells am Stand `8ae0ba9` geprüft und bestanden (`pruefungen/pr-111.md`). Kein Mathematiker hat das gelesen. Neuheit: **unbekannt**, nicht gesucht.

Bezeichnungen aus Pull Request 102: a = μS + ν, r = γ + μI, e = δ + μR, L = re − γδ > 0, M = ae − δν > 0. Eine offene Stadt, alle Sterberaten beliebig positiv, ν ≥ 0, F = W g(y). Von g wird gebraucht: positiv für y > 0, lokal Lipschitz, g(y) ≤ y, q(y) = y/g(y) fällt nicht, und **g(y)/y geht für y → 0 gegen 1**. Es sei R0 = W x0/r > 1 mit x0 = μS e/M.

**Gleichgewicht.** Es gibt genau ein endemisches Gleichgewicht (x\*, y\*, z\*). Denn im Gleichgewicht ist x = x0 − (L/M)y und W(x0 − (L/M)y) = r q(y). Links fällt die Seite bis 0, rechts fällt sie nicht und beginnt bei r. Für y → 0 ist links größer, genau weil R0 > 1 ist.
Ohne „g(y)/y gegen 1“ stimmt das nicht: Bei g(y) = y/2, allen Raten 1, ν = 0 und W = 3 wäre W x0/r = 3/2, ein Gleichgewicht bräuchte aber x = 4/3 > x0 = 1.

**Behauptung.** Jede Lösung mit y(0) > 0 läuft ins endemische Gleichgewicht, und dieses ist stabil. (K) und (B) werden nicht gebraucht.

**Vorab.** Die Lösungen sind beschränkt: Für N = x + y + z ist N' = μS − μS x − μI y − μR z ≤ μS − min(μS, μI, μR) N. Und y(t) > 0 für alle t, weil y' ≥ −r y ist.

**Schritt 1, Filter von y nach −x.** Addiert man die Gleichungen für x und y, fällt die Ansteckung heraus:

```
x̃' + ỹ' = −a x̃ − r ỹ + δ z̃ ,   z̃' = γ ỹ + ν x̃ − e z̃ .
```

Also ist x̃ = −H ỹ + θ(t). Dabei klingt θ exponentiell ab, mit |θ| ≤ C e^{−κt} · (Abstand am Start), und

```
H(s) = ((s + r)(s + e) − γδ) / ((s + a)(s + e) − δν) .
```

Der Nenner hat nur Nullstellen mit negativem Realteil, weil a + e > 0 und M > 0 ist.

**Schritt 2, Vorzeichen.** Für s = iω hat Re H den Zähler (symbolisch nachgerechnet)

```
ω⁴ + ω² (ra + e² + γδ + δν) + L M  >  0 ,
```

und den Nenner |(iω + a)(iω + e) − δν|² > 0. Für ω → ∞ geht Re H gegen 1. Also gibt es c > 0 mit Re H(iω) ≥ c für alle ω. Nach Parseval, angewandt auf ỹ bis zur Zeit T und danach null, ist ∫₀ᵀ ỹ·(Hỹ) dt ≥ c ∫₀ᵀ ỹ² dt.

**Schritt 3, Funktion.** Sei V(y) = ∫ von y\* bis y von (η − y\*)/g(η) dη ≥ 0. Mit y' = W x g(y) − r y und W x\* = r q(y\*) gilt

```
V' = ỹ (W x − r q(y)) = W ỹ x̃ − r ỹ (q(y) − q(y*)) ≤ W ỹ x̃ = −W ỹ (Hỹ) + W ỹ θ .
```

Integriert und mit ỹθ ≤ (c/2)ỹ² + θ²/(2c):

```
V(y(T)) + (Wc/2) ∫₀ᵀ ỹ² dt ≤ V(y(0)) + (W/2c) ∫₀^∞ θ² dt .
```

**Schluss.** Die Lösungen sind beschränkt, also ist auch y' beschränkt und ỹ gleichmäßig stetig. Das Integral von ỹ² ist endlich, also geht ỹ → 0, und mit dem Filter aus Schritt 1 gehen auch x̃ und z̃ → 0. 
**Stabilität.** Liegt der Start nahe am Gleichgewicht, ist die rechte Seite klein, also bleibt V(y(t)) klein. V fällt links von y\* und steigt rechts davon, also bleibt auch ỹ klein. Nach Schritt 1 sind x̃ + ỹ und z̃ die Antwort eines stabilen linearen Systems auf ỹ und den Start, also bleiben auch x̃ und z̃ klein. ∎

**Numerische Kontrolle.** 300 zufällige Sätze von Raten, jede zwischen 0,01 und 10, ohne Ordnung, zur Hälfte mit Impfung und mit g(y) = y/(1 + sy), R0 zwischen 1,1 und 51: alle Verläufe endeten im endemischen Gleichgewicht (größte relative Abweichung 3·10⁻¹⁰). Das Programm liegt nicht im Repo. Die Gegenlese hat mit eigenen Programmen 4500 weitere Städte gerechnet (`pruefungen/code/pr-111/`), auch mit Knicken in g, ohne Abweichung. Das sind Hinweise, keine Belege.

**Was das bedeuten würde.**

- Für eine Stadt wäre die in Pull Request 102 offene Zeile „R0 > 1, (K) und (B) verletzt“ mit Ja beantwortet.
- **Ein Teil davon ist schon bekannt.** Tang, Teng, Abdurahman 2017 verlangen ebenfalls **keine Ordnung der Sterberaten** (Corollary 3.1, siehe `2026-12-22_volltexte-li-tang.md`). Für stetig differenzierbares, steigendes g und Impfung unter ihrer Schranke, also immer bei ν = 0, steht die Aussage dort.
  Darüber hinaus gehen hier nur Impfung oberhalb der Schranke, Knicke in g und fallendes g. Den Fall jeder Impfrate könnte Lahrouz u. a. 2012 enthalten [Z].
- **Für Netze folgt nichts.** Schritt 3 braucht, dass y' durch die eigene Zahl y getrieben wird. Bei mehreren Städten kommt der Druck von außen dazu, und dann hilft der Filter von y nach −x nicht direkt.
- Auch die Methode ist nicht neu: Es ist das Verfahren von Stech, Williams, Thieme und van den Driessche, angewandt auf Raten ohne Ordnung und mit Sättigung. Ob das schon jemand aufgeschrieben hat, ist nicht gesucht.

## 5. Vorschläge für die Texte

Nicht ausgeführt, weil diese Dateien nicht zu meinem Auftrag gehören.

1. **`gruppengroesse/SATZ.md`, Abschnitt 8:** Huang u. a. von [A] auf [V] setzen, „nicht im Volltext gelesen“ gilt nur noch für Dushoff u. a. 1998. Einfügen: Sie zeigen zwei Gleichgewichte knapp unter R0 = 1, bei R0 > 1 nur die Existenz, und keine Wellen in ihrem Mehrgruppenmodell. Der Vorbehalt, W könne dort stehen, entfällt.
2. **`ohne-ordnung/SATZ.md` (Pull Request 102):** Beim „Trick“ Thieme und van den Driessche 1999 als Vorläufer für eine Bevölkerung nennen. Abschnitt 4 hier dort als Satz für eine Stadt aufnehmen, mit Tang u. a. 2017 als Vorläufer.
3. **Pull Request 104** kann bleiben, wie er ist. Die Zeilen zu Thieme und van den Driessche ([Z]) sind durch Abschnitt 3 hier überholt.

## 6. Was weiter offen ist

- **Dushoff, Huang, Castillo-Chavez 1998** und **Lin 1991** (Gruppengröße), **Hethcote, Thieme 1985** und **Thieme 1985** (lokale Stabilität auf Netzen, Satz 2 in Pull Request 102) sind weiterhin nicht im Volltext gelesen. Links stehen in den beiden älteren Notizen.
- **Stech, Williams 1981** ist weniger dringend, weil Thieme und van den Driessche den Satz und die Umkehrung im Wortlaut wiedergeben.
