# Wie schnell pendelt sich eine Epidemie ein, und was ändern Impfen und verbundene Städte?

Stand 24.12.2026, Claude Opus 5.6 (KI). Erkundung: Literatur, Rechnung, zwei kurze Handbeweise. Status der Sätze: **behauptet**, nicht in Lean.
Fassung 2. Eine andere Sitzung desselben Modells hat Fassung 1 geprüft (`pruefungen/pr-182.md`): Sätze und Tabellen bestanden, Text und Abbildung nicht. Hier sind die Befunde nachgerechnet und eingearbeitet (`checks.py`). Neuheit ist **nicht** belegt.
Vorarbeit ohne Impfung: `../geschwindigkeit/SATZ.md`, hier **[G]**. Zeichen: [N] eigene Rechnung (Hinweis, kein Beleg), [T] in Teilen gelesen, [A] nur Abstract.

## 1. Antwort

1. **Impfen macht die Wellen niedriger und seltener, aber die Epidemie kommt davon nicht früher zur Ruhe, sondern eher später** [N].
   Hält der Impfschutz so lange wie der Schutz nach Infektion, brauchen kleine **Schwingungen** mit und ohne Impfung praktisch dieselbe Zeit, um sich zu halbieren. Bis zur Ruhe nach einem Ausbruch dauert es trotzdem länger: im Covid-artigen Beispiel 2,9 Jahre ohne, 3,3 mit mittlerer und 4,8 mit sehr hoher Impfrate.
   Hält der Impfschutz **anders** lang, kommt ein langsamer Teil hinzu: Die Zahl der Infizierten nähert sich ihrem Endwert nur so schnell, wie der Impfschutz nachlässt (Halbierung nach etwa dem 0,7-Fachen seiner Dauer).
   Hält er fünfmal so lang, sind das im Beispiel rund 11 Jahre. Hält er halb so lang, klingen zwar die Schwingungen schneller ab, der langsame Teil aber nicht. Nahe an der Ausrottung dauert es immer länger.
   Ist man erst nach einer Vorlaufzeit ansteckend, dämpft Impfen die Schwingungen etwas stärker: im Beispiel in Abschnitt 5 von 255 auf 202 Tage, und das erst bei 90 % der Rate, die ausrottet [N].
2. **Jede Welle ist niedriger als die vorige**, in einer Stadt, im SIRS-Modell, nach jedem Start, auch mit gleichmäßigem Impfen, **wenn der Impfschutz so lange hält wie der Schutz nach Infektion** (Satz 1). Ohne diese Bedingung ist es falsch, für verbundene Städte zusammen auch (Abschnitt 3).
3. **Verbundene Städte:** Gleiche Städte mit gegenseitigen Kontakten dämpfen kleine Wellen so schnell wie eine einzelne, egal wie stark sie verbunden sind. Ob sie auch im **Gleichtakt** laufen, hängt davon ab, wer wen trifft:
   Trifft jede Stadt jede, genügt 1 % der Kontakte nach außen. Liegen 40 Städte in einer Kette, kommt die erste Welle in der letzten rund 400 Tage nach der ersten an, bei 10 % rund 190 [N].
   Sind Kontakte gegenseitig und die Impfraten nicht höher als die Genesungsraten, kann das Netz das Abklingen kleiner Wellen nicht beliebig bremsen (Satz 2). Bei Ansteckung nur in einer Richtung gilt diese Schranke nicht.
4. **Schon bekannt:** Für eine Stadt steht die Formel mit Impfung bei Nill (2022). Dass die Dämpfung der Schwingungen kaum von der Impfrate abhängt, folgt daraus sofort, ausgesprochen fand ich es dort nicht. Für Satz 1 und 2 fand ich nichts, beide sind aber kurz und können Fachleuten bekannt sein.
5. **Lohnt es sich?** Als kurzer, verständlicher Zusatz ja, als eigenes Hauptergebnis oder eigener Palomar-Eintrag **nein** (Abschnitt 7).

![Wellen und Tempo](results/wellen-tempo.png)

Covid-artiges Beispiel: R0 = 8,2, 7 Tage ansteckend, Schutz im Mittel 3,2 Jahre. Links Impfung ab Tag 0 mit der Hälfte der Rate, die ausrotten würde (im Gleichgewicht 14 Dosen je 100 Personen und Jahr), Impfschutz gleich lang.
Rechts beginnt dieselbe Impfung (Hälfte der ausrottenden Rate) im ruhigen Gleichgewicht ohne Impfung, für drei Dauern des Impfschutzes. „5-mal so lang“ heißt, er hält fünfmal so lange wie der Schutz nach Infektion. In allen drei Fällen halbiert sich die Zahl der Infizierten am Ende, bei 5-mal so langem Schutz fehlt nach 10 Jahren noch viel: 43 % über dem Endwert.

**Keine Vorhersage.** Es fehlen Jahreszeiten, neue Varianten, Verhalten und Zufall, und der Schutz lässt exponentiell nach. Hält er bei fast allen ähnlich lang, können Wellen bleiben (`../wellen-impfung/BERICHT.md`).

## 2. Eine Stadt: die Formel

x Empfängliche, y Infizierte, z Immune, γ Genesung, δ Verlust der Immunität, ν Impfrate der Empfänglichen, β = R0γ:

```
x' = δz − νx − βxy ,   y' = βxy − γy ,   z' = γy + νx − δz .
```

Bei R0 > 1 + ν/δ hat die Linearisierung im Gleichgewicht die Gleichung λ² + (δ + ν + f)λ + f(γ + δ) = 0 mit f = βy* = γ(δ(R0 − 1) − ν)/(γ + δ). Solange es schwingt, klingen kleine Wellen also mit der Rate

```
ρ = ½(δ + ν + f)                                                                          (1)
```

ab. **ν hebt sich fast weg:** Mehr Impfen senkt den Ansteckungsdruck f um fast genau ν. Über alle Impfraten bis zur Ausrottung ändert sich ρ höchstens um den Faktor 1 + δ/γ, bei 7 Tagen und 1 Jahr also um höchstens 2 %. In guter Näherung ist ρ = δR0/2.
Die Wellen werden dagegen seltener: ω² = f(γ + δ) − ρ² sinkt mit f. Kurz vor der Ausrottung verschwindet die Schwingung, und das Einpendeln wird beliebig langsam.

(1) steht der Sache nach bei Nill, Gleichung (4.4): γT_half = 2 ln 2 (1 + a)/(r0c + ab), ohne Geburten mit a = c = δ/γ und b = a + ν/γ. Das ist dasselbe.

**Allgemeiner, nur für die Schwingungen, in führender Ordnung [N]:** Hält der Impfschutz im Mittel 1/δ_v und hat der zeitliche Abstand zwischen zwei Ansteckungen den Variationskoeffizienten cv, dann ist

```
2ρ ≈ δ + ν + f(1 + cv²)/2 ,        f ≈ δ(R0 − 1) − νδ/δ_v .                                (2)
```

Herleitung: Vernachlässigt man die Dauer der Infektion gegen die Immunität, erfüllt eine kleine Schwankung e^(λt) die Gleichung (1 − ĝ(λ))(λ + δ + ν(λ + δ)/(λ + δ_v)) = −f (so im Prüfbericht), ĝ ist die Laplace-Transformierte der Verteilung dieser Abstände. Ersetzt man den Bruch durch 1 und entwickelt bis λ², folgt (2). Keine Fehlerschranke.
**Gültig nur**, wenn die Kreisfrequenz ω ≈ √(f/T) der Wellen viel größer ist als δ, δ_v und ν und f·T klein ist (T: mittlerer Abstand zwischen zwei Ansteckungen). Also nicht nahe der Ausrottung, nicht bei kurzem Impfschutz mit hoher Rate, nicht nahe R0 = 1. Lange Immunität allein genügt nicht.
**(2) verschweigt den langsamen Teil:** Bei δ_v ≠ δ gibt es einen dritten, reellen Eigenwert nahe −δ_v, den die Ersetzung streicht. Bei δ_v = δ ist er genau −δ und betrifft nur die Aufteilung der Immunen, an den Infizierten sieht man ihn nicht.
Verhältnis exakt zu (2), gezählt nur Fälle, die mindestens dreimal so schnell schwingen wie abklingen (|Im λ| > 3|Re λ|): 0,986 bis 1,000 bei der kleinsten gerechneten Skala, bei der größten in Einzelfällen nur 0,37.

- **Folge:** Länger haltender Impfschutz senkt f stärker, als ν die Dämpfung hebt. Deshalb klingen die Schwingungen dann langsamer ab.
- **Kontrolle mit Vorlaufzeit [N]:** Zwei gleich lange Stadien, nur das zweite ansteckend (cv² = 0,5), Abstand zwischen zwei Ansteckungen im Mittel 7 Tage: (2) trifft den genauen Wert in 15 Fällen auf etwa 1 Tag.
- **Folge:** Mit cv < 1 dämpft auch gleich langer Impfschutz die Schwingungen etwas stärker, nach (2) höchstens um den Faktor 2/(1 + cv²), also weniger als 2.

## 3. Satz 1: Jede Welle ist niedriger als die vorige

> **Satz 1.** Eine Stadt, SIRS wie oben, δ > 0, ν ≥ 0, R0 > 1 + ν/δ, Start mit y > 0, nicht im Gleichgewicht. Dann liegt jeder Gipfel von y über y*, jedes Tal darunter. Jeder Gipfel ist niedriger als alle früheren, jedes Tal flacher als alle früheren.

*Beweis.* Sei u = x − x*, h(q) = q − 1 − ln q und W = u²/2 + ((δ + γ)/β) y* h(y/y*). Aus x* = γ/β und z = 1 − x − y folgt u' = −(δ + ν + βy)u − (δ + γ)(y − y*) und y' = βyu, also

```
W' = −(δ + ν + βy) u² ≤ 0 .
```

W fällt streng, denn u = 0 auf einem Zeitstück gäbe y = y*. An einem Gipfel oder Tal ist u = 0, und y'' = βyu' = −β(δ + γ)y(y − y*). Also Gipfel nur über y*, Täler nur darunter (y = y* wäre das Gleichgewicht). Dort ist W = ((δ + γ)/β) y* h(y/y*), und h steigt über 1 und fällt unter 1. ∎

- Aus W(t) ≤ W(0) folgt auch eine Schranke für alle künftigen Gipfel, und Zeiten mit |x − x*| ≥ ε dauern zusammen höchstens W(0)/((δ + ν)ε²).
- Funktionen dieser Bauart sind bekannt (O'Regan u. a. 2010, zitiert bei Jardón-Kojakhmetov u. a.). Letztere zeigen für δ → 0 ohne Impfung, dass die Höchstwerte der **Empfänglichen** von Welle zu Welle fallen (dort Lemma 3) [T].

**Wo er nicht gilt [N]** (Gegenbeispiele in Gleitkommarechnung, nicht streng bewiesen):

- **Impfschutz länger als Schutz nach Infektion:** R0 = 3, 7 Tage, Schutz 1 Jahr, Impfschutz 5 Jahre, zu Beginn 60 % geimpft und 0,1 % infiziert, danach keine Impfung. Gipfel: 1,23 / 0,90 / 0,82 / 0,83 / 0,86 / 0,91 %.
- **Zwei Stadien (SAIRS):** Zwei Stadien von je 3,5 Tagen, nur das zweite ansteckend, R0 = 3, 1 Jahr. Startet man mit allen Infizierten im zweiten Stadium, so vielen wie im Gleichgewicht, und x knapp über 1/R0, steigt der Gipfel von 1,000 auf 1,025 mal Gleichgewicht. In Fassung 1 stieg in 3.772 Paaren keiner, aber dort waren zu Beginn beide Stadien immer gleich besetzt.
- **Gesamtzahl im Netz, auch bei gegenseitigen Kontakten:** Zehn ungleiche Städte aus Abschnitt 5, ε = 0,0001 %, Start in der größten: 12,2 / 5,3 / 2,8 / **1,48 / 1,60** / 1,34 %. Fassung 1 behauptete hier das Gegenteil, weil das Programm kleine Gipfel vorher aussortierte.
  Deutlicher bei Start in einer kleinen Stadt: zehn gleiche Städte 0,06 und dann 30 %. Zwei Städte mit 5 und 95 % der Menschen und 0,01 % Kontakten nach außen: 1,5 und dann 28,8 %.

## 4. Satz 2: Gegenseitige Kontakte

Netz wie in `ZIEL.md`, dazu Impfrate ν_i je Stadt. f_i ist der Ansteckungsdruck im Gleichgewicht. **Kontakte sind gegenseitig** heißt: W_ij = p_i C_ij q_j mit C symmetrisch, p, q > 0. Trifft Stadt i Stadt j, dann auch umgekehrt. Empfänglichkeit, Ansteckungskraft und Größe dürfen je Stadt verschieden sein.

> **Satz 2.** Es gebe ein Gleichgewicht mit Infektion, die Kontakte seien gegenseitig und ν_i ≤ γ_i in jeder Stadt. Dann klingt jede schwingende Eigenschwingung mindestens mit der Rate **½( min_i f_i + min_i (δ_i + ν_i) )** ab.
> Würde außerdem jede Stadt für sich bei diesem f_i schwingen, also 4f_i(γ_i + δ_i) > (f_i + δ_i + ν_i)², dann klingt jede kleine Störung mindestens mit dem kleineren der beiden Werte ½(min f_i + min(δ_i + ν_i)) und min(δ_i + ν_i) ab.

*Beweis.* Wie in [G], Gleichung (2), mit ŷ_i = y_i* v_i und (λ + δ_i + ν_i)ẑ_i = (γ_i − ν_i)ŷ_i:

```
[ 1 + (λ + f_i)/γ_i + (f_i/γ_i)(γ_i − ν_i)/(λ + δ_i + ν_i) ] v_i = (Pv)_i ,    P_ij = x_i* W_ij y_j*/(γ_i y_i*) .
```

(Der Nenner ist in beiden Teilen unten nie null: Entweder ist λ nicht reell, oder es ist λ > −min(δ_i + ν_i).)
P hat Zeilensummen 1. Mit B_i = γ_i y_i*² q_i/(x_i* p_i) ist B_iP_ij = q_iy_i* C_ij q_jy_j* symmetrisch. Also ist Σ B_i v̄_i (Pv)_i reell und höchstens Σ w_i, w_i = B_i|v_i|². Multipliziere mit B_i v̄_i, summiere, und sei λ = −a + iω.

*Schwingend, ω ≠ 0.* Setze g_i = w_i f_i(γ_i − ν_i)/(γ_i|λ + δ_i + ν_i|²) ≥ 0. Der Imaginärteil gibt Σ w_i/γ_i = Σ g_i =: S > 0. Der Realteil gibt Σ (w_i/γ_i)(f_i − a) + Σ g_i(δ_i + ν_i − a) ≤ 0. Also 2aS ≥ S min f + S min(δ + ν).

*Nicht schwingend, λ = −a.* Wäre a < min(δ_i + ν_i), dann müsste für ein i gelten: f_i − a + f_i(γ_i − ν_i)/(δ_i + ν_i − a) ≤ 0, also a² − (f_i + δ_i + ν_i)a + f_i(γ_i + δ_i) ≤ 0. Bei negativer Diskriminante ist das unmöglich. ∎

- **Scharf:** Bei gleichen Städten steht rechts genau (1), die Rate einer Stadt.
- **Vergleich:** Gatti und Como haben ohne Impfung min(f_i, δ_i) für jedes Netz ([G], Satz 1). Hier steht im ersten Teil der **Mittelwert** statt des kleineren Werts, dafür nur bei gegenseitigen Kontakten und für Schwingungen.
- **Die Voraussetzung wird gebraucht [N]:** Von 20.000 Zufallsnetzen mit einseitigen Wegen verletzten 155 die Schranke, das schlechteste erreichte 25 % davon. Von 20.000 mit gegenseitigen Kontakten verletzte keines (kleinstes Verhältnis 1,0001).
  Im Ring aus 80 gleichen Städten hat das Netz bei einseitiger Ansteckung 76 % der Rate einer Stadt, bei gegenseitiger 100 %.
- **Falsch, auch bei gegenseitigen Kontakten:** „mindestens so schnell wie die langsamste Stadt allein bei gleichem f_i“. 116 von 20.000 Netzen verletzen das (`versuche/einpendeln-wellen.md`).

## 5. Was man in der Rechnung sieht [N]

**Eine Stadt.** Start mit 1 Infizierten je Million, sonst alle empfänglich, Impfung ab Tag 0, Impfschutz gleich lang. Anteil q der Impfrate, die ausrottet; Dosen je 100 Personen und Jahr im Gleichgewicht. „Spürbar“: späterer Gipfel über dem 1,2-Fachen des Gleichgewichts. „Ruhig“: ab dann bleibt die Zahl der Infizierten innerhalb von 20 % des Gleichgewichts.

| Beispiel | q | Dosen | Halbierung, Tage | Tage je Welle | spürbare spätere Wellen | ruhig nach, Jahre | Gleichgewicht, % infiziert | 1., 2., 3. Gipfel, % |
|---|---|---|---|---|---|---|---|---|
| Covid-artig, Schutz 9 Monate | 0 | 0 | 47 | 106 | 1 | 0,5 | 2,19 | 62 / 3,7 / 2,5 |
| | 0,5 | 59 | 47 | 154 | 1 | 0,6 | 1,09 | 48 / 1,6 / 1,1 |
| | 0,9 | 105 | 46 | 509 | 0 | 0,8 | 0,22 | 37 |
| Covid-artig, Schutz 3,2 Jahre | 0 | 0 | 199 | 213 | 4 | 2,9 | 0,52 | 62 / 3,2 / 1,4 |
| | 0,5 | 14 | 198 | 304 | 3 | 3,3 | 0,26 | 59 / 1,3 / 0,49 |
| | 0,9 | 25 | 198 | 722 | 1 | 4,8 | 0,05 | 56 / 0,09 / 0,05 |
| R0 = 3, Schutz 1 Jahr | 0 | 0 | 171 | 227 | 3 | 2,3 | 1,25 | 30 / 4,9 / 2,3 |
| | 0,5 | 33 | 170 | 325 | 2 | 2,4 | 0,63 | 23 / 1,9 / 0,88 |
| | 0,9 | 60 | 169 | 802 | 1 | 3,9 | 0,13 | 17 / 0,16 |

- **Der zweite Gipfel ist viel kleiner als der erste**, in dieser Tabelle ohne Impfung 6- bis 19-mal.
- Die Raten sind aus `../wellen-impfung/BERICHT.md` übernommen (Quellen dort). R0 = 3 mit 1 Jahr ist ein gewähltes Beispiel.
- **Grippe-artig (R0 = 1,28, Schutz 7 Jahre): Das Modell ist hier unbrauchbar.** Es gibt 48 Jahre bis zur Ruhe an, aber zwischen den Wellen sinkt der Anteil der Infizierten auf 10⁻¹⁷. In Wirklichkeit wäre die Infektion dort erloschen.
  **Auch beim Schutz von 3,2 Jahren ist das ein Problem:** Im tiefsten Tal sind je Million 1,5 Menschen infiziert ohne Impfung, 0,15 bei q = 0,5 (die Kurve im Bild) und 0,002 bei q = 0,9. Das letzte wäre weniger als ein Mensch in ganz Deutschland, die Zeile mit q = 0,9 ist deshalb ebenso wenig brauchbar. Bei q = 0,5 entscheidet in kleineren Regionen der Zufall.
- Beginnt die Impfung erst am ersten Gipfel, ist das Bild dasselbe.

**Dauer des Impfschutzes.** R0 = 8,2, 7 Tage, Schutz nach Infektion 3,2 Jahre. „Langsamster Teil“: der langsamste Vorgang, den man an den Infizierten sieht. Jahre, bis die Zahl der Infizierten innerhalb von 20 % / 5 % des Gleichgewichts bleibt.

| Impfschutz | q | Halbierung der Schwingungen, Tage | Halbierung des langsamsten Teils, Tage | nach einem Ausbruch, Jahre | Impfbeginn im ruhigen Gleichgewicht, Jahre |
|---|---|---|---|---|---|
| halb so lang | 0,25 | 163 | 403 | 2,6 / 3,9 | 1,3 / 2,9 |
| | 0,5 | 138 | 400 | 3,1 / 4,7 | 2,4 / 4,8 |
| | 0,75 | 120 | 389 | 7,9 / 9,5 | 6,3 / 8,3 |
| gleich lang | 0,25 | 198 | 198 | 3,0 / 4,0 | 0,1 / 1,4 |
| | 0,5 | 198 | 198 | 3,3 / 4,1 | 0,9 / 2,1 |
| | 0,75 | 198 | 198 | 3,6 / 4,8 | 1,4 / 2,6 |
| doppelt | 0,25 | 223 | 1.621 | 3,7 / 7,7 | 0,7 / 7,7 |
| | 0,5 | 254 | 1.623 | 5,8 / 14,6 | 5,9 / 14,8 |
| | 0,75 | 295 | 1.628 | 12,8 / 21,7 | 13,0 / 21,9 |
| fünfmal | 0,25 | 241 | 4.052 | 5,4 / 26,6 | 4,6 / 26,8 |
| | 0,5 | 306 | 4.055 | 22,1 / 44,3 | 22,2 / 44,4 |
| | 0,75 | 419 | 4.062 | 39,7 / 61,9 | 39,9 / 62,1 |

- **Länger haltender Impfschutz:** Die Schwingungen laufen um einen Wert, der jahrelang sinkt. Bei fünfmal so langem Schutz und q = 0,75 sind nach 10 Jahren noch 2,3-mal so viele infiziert wie am Ende.
- **Kürzer haltender Impfschutz** bringt höchstens nach einem Ausbruch und bei q ≤ 0,5 etwas früher Ruhe (bis 20 %: 2,6 statt 3,0 und 3,1 statt 3,3 Jahre). Bei q = 0,75 und bei Impfbeginn im ruhigen Gleichgewicht dauert es länger. Die Zeile mit q = 0,75 hat ein unrealistisch tiefes Tal (unter 10⁻¹³ der Bevölkerung).
- Über Jahrzehnte ändern sich Virus, Bevölkerung und Verhalten. Diese Zeiten beschreiben nur das Modell.

**Mit Vorlaufzeit** (zwei gleich lange Stadien, nur das zweite ansteckend, Impfschutz gleich lang), Schutz 3,2 Jahre: Halbierung der Schwingungen nach 255 Tagen ohne Impfung, 223 bei q = 0,5, 202 bei q = 0,9.

**Zehn Städte**, verschieden groß, **jede trifft jede**, Start immer in der **größten**. ε = Anteil der Kontakte nach außen, gegenseitig. „Ungleich“: Kontaktzahl und Schutzdauer streuen um etwa 30 %.

| R0 = 3, Schutz 1 Jahr | ε | Halbierung, Tage | Abstand der ersten Wellen, Tage | erster Gipfel aller, % | ruhig: gesamt / letzte Stadt, Jahre |
|---|---|---|---|---|---|
| gleich | 0,0001 % | 171 | 39 | 21 | 2,3 / 2,4 |
| | 1 % | 171 | 8 | 27 | 2,3 / 2,3 |
| | 10 % | 171 | 1 | 30 | 2,3 / 2,3 |
| ungleich | 0,0001 % | 328 | 129 | 12 | 1,9 / 4,6 |
| | 1 % | 206 | 40 | 18 | 2,3 / 2,7 |
| | 10 % | 164 | 20 | 21 | 2,1 / 2,1 |

- **Kopplung gleicht an.** Ungleiche, kaum verbundene Städte warten auf die langsamste. Mehr Kontakt lässt alle etwa gleich schnell zur Ruhe kommen, dafür fallen die ersten Wellen zusammen und der gemeinsame Gipfel wird höher.
- **Die Lage zählt.** 40 gleich große, gleiche Städte, Start in der ersten, Tage zwischen dem ersten Gipfel der ersten und der letzten Stadt: trifft jede jede, 19 bei ε = 1 % und 8 bei 10 %. Treffen sich nur Nachbarn in einer Kette, 398 und 193. Eine Welle dauert hier 227 Tage.
  Der Prüfbericht nennt für die Kette bei 1 % rund 200 Tage. Dort (wie in meinem ersten Lauf) starten die übrigen Städte mit einer winzigen künstlichen Zahl Infizierter, die von selbst wächst, bevor die Welle ankommt. Ohne sie sind es 398, und das passt zu den 91 Tagen, die der Prüfbericht für zehn Städte in einer Kette hat (rund 10 je Schritt).
- **Gleich viele Dosen auf alle oder nur auf die halbe Region:** Am Tempo ändert das fast nichts (170 gegen 164 bis 169 Tage). Im Gleichgewicht sind bei Verteilung auf alle bis zu 3 % weniger infiziert (10 % Kontakte nach außen). Nur zwei Beispiele, je zwei Kopplungen.

## 6. Was bekannt ist

Kurze Suche mit alphaXiv, Websuche, PubMed und Palomar, kein MathSciNet, zbMATH oder Google Scholar.

- **Eine Stadt mit Impfung:** F. Nill, [arXiv 2211.09005](https://arxiv.org/abs/2211.09005) (2022, Fassung vom Mai 2023) [T]: Eigenwerte, Halbwertszeit (4.4), Wellenlänge (4.5), Bereich, in dem es schwingt, Tabellen bei festen Impfraten. Folgerung dort: starke Dämpfung, Wellen in der Wirklichkeit wohl nicht erkennbar. Sie beruht auf Schutzdauern vom 5- bis 50-Fachen der Ansteckungsdauer. Das Beispiel hier mit 3,2 Jahren liegt beim 167-Fachen, dort verliert eine Schwingung ohne Impfung je Welle nur etwa die Hälfte.
- **Netze:** Gatti und Como, [arXiv 2604.21065](https://arxiv.org/abs/2604.21065), wie in [G] gelesen: Schranke min(f, δ), ohne Impfung.
- **Gleichtakt:** Laut PubMed-Abstract zeigen Lloyd und May 1996 ([DOI](https://doi.org/10.1006/jtbi.1996.0042)) [A], dass Teilregionen ohne Jahreszeiten oft schon bei schwacher Kopplung im Gleichtakt schwingen. Der Gleichtakt in Punkt 3 in Abschnitt 1 ist insoweit **nicht neu**. Ob dort auch die Dämpfung der einzelnen Schwingungen steht, konnte ich nicht nachlesen. Das ist die wichtigste Lücke für Satz 2.
- **Welle für Welle bei langer Immunität:** Jardón-Kojakhmetov, Kuehn, Pugliese, Sensi, [arXiv 2002.00354](https://arxiv.org/abs/2002.00354) [T].
- **Verteilung der Schutzdauer:** Nevermann und Gros, [arXiv 2411.02146](https://arxiv.org/abs/2411.02146) [T]: Wellen bleiben, wenn der Schutz bei fast allen ähnlich lang hält. Impfen kommt in den gelesenen Teilen nicht vor.
- **Lean:** Die Websuche fand mehrere Epidemiemodelle in öffentlichen Repos, keines mit einer Aussage zum Tempo. Ich kenne sie nur aus den Suchauszügen. Bei Palomar gab es unter sechs Suchwörtern keinen passenden Eintrag, siehe Abschnitt 8.
- **Nicht gesucht:** Formel (2) in der Literatur. Die Anfrage dazu hat ein Sicherheitsfilter der Websuche abgelehnt (24.12.2026, Hilfsmodell der Suche, Kennzeichen „bio“). Ich habe sie nicht umformuliert. (2) ist vermutlich bekannt.

## 7. Was erreichbar wäre, und lohnt es sich?

| Aussage | Nutzen | Aufwand | Urteil |
|---|---|---|---|
| Impfen senkt Wellen, bringt aber nicht früher Ruhe | verständlich und praktisch: Wellen nach Impfbeginn sind kein Zeichen, dass Impfen versagt | Formel bekannt, Lean gering | **als Erklärung ja**, kein neuer Satz |
| Satz 1, jede Welle niedriger, eine Stadt | anschaulich | Lean gering | **lohnt als kleiner Zusatz**, falls gewünscht |
| Satz 1 für SAIRS, für ungleich langen Schutz oder für die Gesamtzahl im Netz | – | nach den Gegenbeispielen in Abschnitt 3 falsch | **nein** |
| Satz 2, gegenseitige Kontakte | eher für Fachleute | Lean mittel, erst Lloyd und May 1996 im Volltext lesen | **vorerst nein** |
| Ausdrückliche Zeit bis zur Ruhe für jeden Start im Netz | wäre der eigentliche Wunsch | hoch, Schranken vermutlich viel zu grob | **nein** |

**Empfehlung:** Nicht weiter ausbauen und nicht in den Eintrag zum Netzsatz aufnehmen. Der Netzsatz sagt, dass es sich einpendelt. Wie schnell, hängt stark von Größen ab, die im Modell nur grob stehen, vor allem davon, wie der Schutz nachlässt.

## 8. Nachrechnung

`sh run_all.sh`, etwa eine Minute, Ausgaben in `results/`. Vom selben Verfasser wie die Beweise. Den Stand nach Fassung 1 hat noch niemand sonst gelesen.

- `one_city.py`: Kontrolle (Modell mit zwei gleichen Stadien gibt das SIRS-Spektrum auf 2·10⁻¹⁴), Formel (2) auch mit Vorlaufzeit, Tabelle, Schwingungen je nach Dauer des Impfschutzes, Gipfelvergleich (SIRS: 2.951 Paare, keines steigend).
- `network.py`: Satz 2 an 40.000 Netzen samt Gegenprobe mit einseitigen Wegen, Ring, zehn Städte, ungleiche Impfung.
- `checks.py`: Befunde des Prüfberichts, also langsamer Teil, Zeiten bis zur Ruhe, Täler, steigende Gipfel, Kette.
- `figure.py`: Abbildung.
