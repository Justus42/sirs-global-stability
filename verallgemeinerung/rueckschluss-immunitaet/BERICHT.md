# Lässt sich die Dauer der Immunität aus Fallzahlen ablesen?

Vorprüfung vom 26.12.2026, eine Runde, kein Lean. Auftrag: Justus, 26.12., Punkt 1. **Status: behauptet.** Eine
andere Sitzung liest gegen, maßgeblich ist deren Prüfbericht. Ihre Hinweise zu PR 295 sind eingearbeitet. Die Rechnungen sind Numerik.

## 1. Urteil

**Lohnt sich als kleiner Satz, lohnt sich nicht als Verfahren für echte Fallzahlen.**

- **Der Satz ist fast fertig.** Wiederholt sich β jährlich und der Verlauf nicht, legen perfekte Fallzahlen die Immunitätsdauer
  bis auf höchstens einen falschen Wert fest. Pendelt das Verhältnis Immune zu Empfänglichen von Jahr zu Jahr, bleibt gar kein falscher
  Wert. Der Beweis ist elementar und passt auf eine Seite. In einer begrenzten Suche fanden wir ihn nirgends.
- **Der praktische Nutzen ist gering.** Er setzt voraus, dass Meldequote, Infektionsdauer und Form des Immunitätsverlusts bekannt sind.
  Sind Meldequote und Form unbekannt, lag die Schätzung im Rechenbeispiel um den Faktor 2,6 bis 3,3 daneben. Schätzverfahren für den
  Immunitätsverlust aus Fallzeitreihen gibt es außerdem seit 2004 (Abschnitt 4).
- **Vorschlag:** gegenlesen lassen, dann bis nach dem Eintrag zur Altersstruktur ruhen lassen. Ein späterer Lean-Beweis ist nach
  meiner Schätzung ein Auftrag für einen Thread, dazu das Prüfen. Weiter forschen nur an der Frage in Abschnitt 6.

## 2. Antworten in Kürze

Bekannt sind, wo nicht anders gesagt: Neuinfektionen λ(t) ohne Fehler, Genesungsrate γ, Infizierte am Anfang, Bevölkerungsgröße.
**Nicht** bekannt sein muss, wie viele am Anfang immun sind. „Dauer“ ist der Mittelwert 1/δ.

| Annahme über β(t) und Rest | Exakt bestimmbar bei perfekten Daten? |
|---|---|
| β(t) beliebig | **Nein.** Zu jeder kürzeren Dauer passt ein β(t). Nur zu lange Dauern scheiden aus, wenn sonst die Empfänglichen ausgingen |
| β jährlich gleich, Verlauf auch jährlich gleich | **Nein.** Periodizität hilft hier gar nicht, auch nicht für Meldequote und Form der Immunität |
| β jährlich gleich, Verlauf wiederholt sich erst nach 2, 3, … Jahren | **Ja, eindeutig** (Satz 3) |
| β jährlich gleich, sonstiger Verlauf, mehr als ein Jahr Daten | **Bis auf höchstens einen falschen Wert** (Satz 2). Ein solches Paar haben wir numerisch gefunden, nicht streng nachgewiesen (Abschnitt 3) |
| wie oben, Meldequote unbekannt | **Ja, wenn** zu einer Jahreszeit vier Jahre genügend verschieden sind (Satz 4). Der Fall der Zweijahreswelle ist offen |
| wie oben, beliebige Form des Immunitätsverlusts | **Nein**, nach keiner endlichen Beobachtungszeit (Satz 5). Klein sein kann der Spielraum nur für die immune Zeit im Beobachtungsfenster. Die mittlere Dauer insgesamt hat keine Obergrenze |
| Geburten und Sterben mit bekannter gleicher Rate μ | Wie Satz 3, unter einer milden Zusatzbedingung (Abschnitt 5) |
| Infektionsdauer unbekannt | Bei jährlich gleichem Verlauf nein. Sonst nicht untersucht |

Der ungeprüfte Ausgangspunkt stimmt im Kern, mit einer Korrektur: Es passt nicht „fast jede“ Rate, sondern jede schnellere, und
langsamere nur bis zu einer Grenze. Fallzahlen allein liefern also höchstens eine **Obergrenze** für die Immunitätsdauer, und das
nur bei exponentiellem Verlust. Diese Obergrenze gilt auch bei unbekannter Meldequote, wenn man vorsichtig rechnet, als wären alle Fälle gemeldet.

## 3. Rechenbeispiel

![Zwei Immunitätsdauern, dieselben Fallzahlen](zwilling.png)

**Ein Zwilling.** Über 1,1 Jahre erzeugen eine mittlere Immunität von 1 Jahr und eine von 6 Monaten dieselben Neuinfektionen, beide mit einem
β, das sich im überlappenden Zeitraum jährlich wiederholt (Abweichung höchstens 3·10⁻¹⁰, `results/twin.txt`). Das ist Numerik, kein strenger
Nachweis. Mehr als 1,1 Jahre habe ich nicht erreicht. Ein kurzer Versuch mit zwei vollen Jahren blieb ohne Ergebnis und sagt nichts.

**Perfekte Daten** (`results/exact.txt`). Gezeigt ist, wie stark das zurückgerechnete β von Jahr zu Jahr schwanken müsste:

| Verlauf, wahre Dauer | angenommene Dauer | nötige Schwankung von β |
|---|---|---|
| jedes Jahr gleich, 1 Jahr | 3 Monate bis 1,5 Jahre | 0 (Rechengenauigkeit) |
| nach Einschleppung, 6 Jahre Daten, 1 Jahr | 1 Jahr / 0,9 / 1,25 Jahre | 0 / 1,8 % / 4,8 % |
| Zweijahreswelle, 10 Jahre | 10 / 8 / 12 Jahre | 0 / 9 % / 7 % |
| Zweijahreswelle, Meldequote frei, 10 Jahre | 10 / 6 / 14 / 40 Jahre | 0 / 0,6 % / 0,3 % / 0,7 % |

Die letzte Zeile ist die wichtigste: Ohne bekannte Meldequote trennt bei der Zweijahreswelle nur eine β-Schwankung unter 1 % eine Dauer von
6 Jahren von einer von 40 Jahren. Rechnerisch bestimmbar heißt hier nicht praktisch schätzbar.

**Praktisch schätzbar?** Zehn Jahre Wochenzahlen, β schwankt zufällig um 5 %, die Schwankung hält etwa 6 Monate an, wahre mittlere Dauer 1 Jahr.
Geschätzt wird unter der Annahme exponentieller Immunität. Angegeben sind Median und 5- bis 95-%-Bereich aus 60 Läufen
(`results/practical_*.txt`):

| Wahre Form, Verlauf | Meldequote bekannt | Meldequote unbekannt |
|---|---|---|
| exponentiell, nach Einschleppung | 0,97 (0,91–1,04) | 1,01 (0,91–1,27) |
| exponentiell, eingependelt | 0,89 (0,75–0,95) | 0,73 (0,51–1,22) |
| Erlang mit 3 Stufen, nach Einschleppung | 1,11 (1,06–1,18) | **2,56 (1,78–6,10)** |
| Erlang mit 3 Stufen, eingependelt | 1,09 (1,04–1,14) | **3,30 (1,83–15,1)** |

- Mit bekannter Meldequote liegt der Median höchstens 11 % neben dem wahren Wert, aber **mit systematischem Fehler**: In drei der vier Fälle
  liegt der wahre Wert 1 außerhalb des Bereichs. Exponentiell und eingependelt wird die Dauer zu kurz geschätzt, bei falsch angenommener Form
  rund 10 % zu lang. Der Bereich täuscht also Genauigkeit vor.
- Im eingependelten Zustand kommt die Information allein aus den kleinen zufälligen Abweichungen von Jahr zu Jahr.
- Ist die Meldequote unbekannt **und** die Form falsch angenommen, liegt der wahre Wert ebenfalls außerhalb, und die Dauer wird deutlich überschätzt.
- Ein wöchentlicher Meldefehler von 10 % verbreitert die Bereiche weiter: eingependelt 0,75–1,05 Jahre, ohne Meldequote 0,38–1,35
  (dort β-Schwankung ohne Gedächtnis, 30 Läufe).

Das Modell ist idealisiert: eine gemischte Bevölkerung, eine Virusvariante, keine Impfung, konstante Meldequote, R0 = 2. Echte Daten sind schwieriger.

**Beliebige Form** (`results/kernel.txt`): Nach einer Einschleppung in eine ganz empfängliche Bevölkerung mit bekannter Meldequote lassen
3 Jahre perfekter Daten für die mittlere immune Zeit im Beobachtungsfenster 0,91 bis 1,03 Jahre zu (wahr 0,96). Nach 6 Jahren sind es 1,005 bis
1,009 (wahr 1,007). Der Spielraum ist hier also klein, aber **nur für die Zeit im Fenster**. Was nach dem Ende der Beobachtung geschieht, legen die
Daten nicht fest. Bleibt ein kleiner Rest sehr lange immun, wird die mittlere Dauer insgesamt beliebig groß.

## 4. Literatur

Gelesen heißt: Volltext oder die einschlägigen Seiten als ausgelesener Text.

- **Der Ausgangspunkt ist bekannt.** Pollicott, Wang und Weiss ([arXiv 0907.3529](https://arxiv.org/abs/0907.3529), gelesen) zeigen, dass sich fast
  jeder Infektionsverlauf mit einem passenden β(t) exakt erzeugen lässt. Abschnitt IV.A.2 nennt den Fall mit nachlassender Immunität, und die
  Bedingung dort hängt nicht von der Rate des Immunitätsverlusts ab.
- **Konstantes β:** Kubik u. a. ([arXiv 2506.11583](https://arxiv.org/abs/2506.11583), gelesen) zeigen, dass im SIRS-Modell alle Raten samt
  Meldequote bestimmbar sind, wenn ein unbekannter Anteil der Infizierten gemessen wird und der Verlauf nicht im Gleichgewicht ist.
- **Schätzverfahren für den Immunitätsverlust aus Fallzeitreihen gibt es schon.** Koelle und Pascual 2004 ([doi](https://doi.org/10.1086/420798), nur
  Abstract über Suchauszüge) rekonstruieren den Verlauf der Immunität aus Fall- und Bevölkerungszahlen, trennen ihn von Jahreszeit und langsamen Änderungen und
  melden für Cholera einen Verlust über etwa 9 Jahre. Xia, Gog und Grenfell 2005 ([doi](https://doi.org/10.1111/j.1467-9876.2005.05383.x), nur
  Abstract über Suchauszüge) schätzen mit einem SIRS-Zeitreihenmodell für Grippe in Frankreich und den Niederlanden einen raschen Verlust. Beide melden, dass das
  Verfahren an simulierten Daten funktioniert. Ob sie auch Eindeutigkeit behandeln, ist aus den Abstracts nicht zu sehen.
- **β mit vorgegebener Formel aus der Luftfeuchte:** Zhang u. a. 2022 ([doi](https://doi.org/10.3390/v14122795), über PubMed, gelesen) melden
  Bestimmbarkeit, wenn die Zahl der Infizierten beobachtet wird. Für Neuerkrankungen versagt ihre Methode nach eigener Angabe.
- **SIR mit Jahreszeiten:** Evans u. a. 2005 ([doi](https://doi.org/10.1016/j.mbs.2004.10.011), nur Abstract über Suchauszüge) melden, dass das Modell
  ohne Kenntnis wichtiger Größen nicht bestimmbar ist. Die Vorfassung von 2002
  ([PDF](https://folk.ntnu.no/skoge/prost/proceedings/ifac2002/data/content/01663/1663.pdf)) hat die gegenlesende Sitzung gelesen, ich konnte sie nicht
  öffnen: Dort ist β = β₀(1 + β₁ cos 2πt), und die Immunität geht nicht verloren. Die Vorfassung ist demnach kein Vorläufer von Satz 3. Die Fassung
  von 2005 bleibt ungelesen. Ebenfalls ungelesen: Chapman und Evans 2009 ([doi](https://doi.org/10.1016/j.bspc.2009.02.003), unvollständige Immunität).
- **Übersicht mit frei veränderlichem β:** Massonis u. a. ([arXiv 2006.14295](https://arxiv.org/abs/2006.14295), in Teilen gelesen) prüfen 255
  Modellfassungen. Einen Fall mit jährlich wiederholtem, sonst freiem β habe ich dort nicht gesehen.
- **Meldequote und Vorimmunität im SIR-Modell:** Bergström u. a. ([arXiv 2506.07825](https://arxiv.org/abs/2506.07825), gelesen): aus Fallzahlen allein
  nicht zugleich mit β bestimmbar, mit einer Stichprobe zur Immunität schon.
- **Pant, Saucedo und Pogudin 2026** ([doi](https://doi.org/10.64898/2026.01.16.26344284), einschlägige Seiten gelesen): nur Modelle mit festen Raten. Auch
  hier genügt oft eine einzige Zusatzmessung.
- **Praxis:** Wearing und Rohani 2009 ([doi](https://doi.org/10.1371/journal.ppat.1000647), Hauptteil gelesen) schätzen für Keuchhusten mindestens 30 Jahre, mit fest
  angenommener Meldequote und Jahreszeitenstärke. Mit anderen Annahmen verschiebt sich ihr Bereich von 60–100 auf 30–80 Jahre.

**Lücke:** Einen Satz zu frei wählbarem, jährlich wiederholtem β und unbekanntem Immunitätsverlust fand ich nicht. Gesucht habe ich in alphaXiv, PubMed
und im Web. Google Scholar, MathSciNet und zbMATH habe ich nicht durchsucht. Neuheit ist damit nicht belegt.

## 5. Sätze und Beweise

Zeiteinheit ein Jahr, Bevölkerung 1. S' = −βSI + δR, I' = βSI − γI, R = 1 − S − I, mit β > 0 stetig, S, I > 0, R ≥ 0, δ > 0. Beobachtet wird
λ = βSI auf [0, T], γ und I(0) sind bekannt. Dann ist I bekannt. Eine **andere Erklärung** ist ein δ̃ ≠ δ mit eigenem R̃(0) ≥ 0, sodass
R̃' = γI − δ̃R̃, S̃ = 1 − I − R̃ > 0 und β̃ = λ/(S̃I).

**Satz 1 (β frei).** Jedes δ̃ > δ ist eine andere Erklärung. Ein δ̃ < δ ist genau dann eine, wenn für ein R̃(0) ≥ 0 stets I + R̃ < 1 bleibt.
*Beweis.* Mit R̃(0) = R(0) und δ̃ > δ ist R̃ ≤ R, also S̃ ≥ S > 0. Der Rest ist die Definition. ∎

**Jährlich gleicher Verlauf.** Sind λ und I 1-periodisch, wähle für irgendein δ̃ die 1-periodische Lösung R̃. Bleibt S̃ > 0, ist β̃ von selbst
1-periodisch. Dasselbe gilt für jede Meldequote, jedes γ und jede Verteilung der Immunitätsdauer, solange S̃ > 0.

Ab jetzt sei β 1-periodisch und T > 1. Ein **Zwilling** ist eine andere Erklärung, deren β̃ ebenfalls 1-periodisch ist. Setze h = S̃/S = β/β̃,
P = (1 − I)/S = 1 + R/S und Δf(t) = f(t+1) − f(t).

**Hilfssatz.** (a) h ist 1-periodisch und h' + (δ̃ − δ)h − (h − 1)βI + (δh − δ̃)P = 0.
(b) h(t) ≠ 1 für alle t in [0, T−1].
*Beweis.* (a) Setze S̃ = hS in S̃' = −βSI + δ̃(1 − I − S̃) ein, benutze S' und teile durch S. (b) Sei δ̃ > δ, sonst vertausche die Rollen.
E = R − R̃ = (h − 1)S erfüllt E' = −δ̃E + (δ̃ − δ)R, und R > 0 für t > 0. Wäre h(t) = 1, so E(t) = 0, also E(t+1) > 0. Aber h(t+1) = h(t) = 1
gibt E(t+1) = 0. ∎

**Satz 2.** Es gebe einen Zwilling, und der Verlauf sei nicht 1-periodisch. Dann ist ΔP(t) ≠ 0 für alle t in [0, T−1]. R/S liegt also
**zu jeder Jahreszeit immer höher oder immer tiefer als ein Jahr davor**. Außerdem gibt es höchstens einen Zwilling.
*Beweis.* Die Differenz von (a) zwischen t+1 und t ist (δh − δ̃)ΔP = (h − 1)βΔI. Ist ΔP(t) = 0, so folgt mit (b) ΔI(t) = 0, dann auch ΔS(t) = 0.
Der Zustand kehrt nach einem Jahr zurück, und weil β 1-periodisch ist, ist der ganze Verlauf 1-periodisch, Widerspruch. ΔP ist stetig und hat daher
ein festes Vorzeichen. Zur Eindeutigkeit: Mit e = δ̃ − δ lautet die Differenz (h − 1)(δΔP − βΔI) = eΔP. Die rechte Seite ist nicht 0, also
h = 1 + em mit m = ΔP/(δΔP − βΔI). Dieses m hängt nur vom wahren Verlauf ab und ist nie 0. Einsetzen in (a) und Teilen durch e gibt
e = (−m' − 1 + mβI + P − δmP)/m. Die rechte Seite enthält e nicht. ∎

**Satz 3.** Wiederholt sich der Verlauf genau alle p Jahre, p ≥ 2, aber nicht jährlich, und ist T ≥ p, dann gibt es keinen Zwilling.
*Beweis.* ΔP(0) + ΔP(1) + … + ΔP(p−1) = P(p) − P(0) = 0, und 0, …, p−1 liegen in [0, T−1]. Also hat ΔP kein festes Vorzeichen, gegen Satz 2. ∎
Auch lebenslange Immunität (δ̃ = 0) ist damit ausgeschlossen: Hilfssatz und Satz 2 gelten unverändert für δ̃ = 0.
Dasselbe gilt für jeden Verlauf, bei dem ΔP einmal das Vorzeichen wechselt, etwa beim gedämpften Pendeln nach einer Einschleppung. Im Beispiel
geschieht das nach 0,10 Jahren (`results/criterion.txt`). Beim Zwilling aus Abschnitt 3 bleibt ΔP dagegen negativ, und die Formel für e gibt
konstant 1, wie sie muss.

**Satz 4 (Meldequote unbekannt).** Angenommen werden κ-mal so viele Infektionen, κ > 0 unbekannt, auch am Anfang. Sind zu einer Jahreszeit für vier
Jahre die Vektoren (S, SI, I, 1) linear unabhängig, so folgt κ = 1 und δ̃ = δ.
*Beweis.* Wie in (a): S[h' + (δ̃ − δ)h] + (κ − h)βSI + (κδ̃ − δh)I + (δh − δ̃) = 0. Die Klammern hängen nur von der Jahreszeit ab, also sind zu dieser
Jahreszeit alle vier 0. Die zweite gibt h = κ, damit die dritte δ̃ = δ und die vierte h = 1. ∎
Beispiel für die Voraussetzung: In den ersten vier Jahren nach Einschleppung ist sie numerisch erfüllt (kleinster Singulärwert der normierten Matrix 0,05 zur
günstigsten Jahreszeit, `results/independence.txt`).

**Satz 5 (Form unbekannt).** Statt e^(−δs) sei eine beliebige fallende Kurve G̃(s) mit G̃(0) = 1 erlaubt: der Anteil, der s Jahre nach der Genesung noch
immun ist. Ist β zweimal stetig differenzierbar, gibt es zu jedem endlichen T unendlich viele G̃ mit denselben λ auf [0, T] und 1-periodischem β̃ > 0.
*Beweis.* Wähle h glatt, 1-periodisch, nahe 1, gleich 1 nahe t = 0, aber nicht konstant. Gesucht ist k = G̃ − G mit γ∫₀ᵗ I(t−s)k(s)ds = f := (1 − h)S.
Ableiten gibt γI(0)k + γ∫₀ᵗ I'(t−s)k(s)ds = f', eine Volterra-Gleichung zweiter Art mit genau einer Lösung. k ist in C¹ klein, wenn h − 1 in C² klein ist, und
k(0) = 0. Weil G' auf [0, T] unter einer negativen Schranke liegt, fällt G + k noch. Jenseits von T setzt man beliebig fallend fort. Die anfangs
Immunen behandelt man in beiden Fällen gleich. ∎

**Geburten und Sterben** (Rate μ bekannt, Neugeborene empfänglich, γ entsprechend um μ größer): Die Differenz wird
(δh − δ̃)ΔP = (h − 1)Δ(βI − μ/S). Bei ΔP = 0 folgt ΔS = 0 oder β(1 − I(t))S(t+1) = μ. Satz 3 gilt also, wenn β(1 − I(t))S(t+1) > μ für alle t.
Das ist bei üblichen Raten weit erfüllt, denn βS liegt nahe γ. Von Hand hergeleitet, nicht nachgerechnet.

## 6. Die offene Frage

> **β sei 1-periodisch und sonst frei, der Verlauf wiederhole sich genau alle zwei Jahre. γ ist bekannt, die Meldequote nicht. Legen perfekte
> Fallzahlen dann Immunitätsdauer und Meldequote zugleich fest?**

Satz 4 greift hier nie, weil es nur zwei verschiedene Jahre gibt, und das Vorzeichenargument aus Satz 2 versagt. Im Beispiel (`exact.txt`) wird β nur beim wahren
Paar exakt periodisch, aber für andere Dauern beinahe. Ein „Ja“ hätte praktisch wenig Wert, ein „Nein“ wäre die brauchbarere Warnung.
Zweitrangig offen: Gibt es Zwillinge bei bekannter Meldequote auch über zwei und mehr volle Jahre?

## 7. Was von Gemini stammt

Justus gab während der Arbeit eine Einschätzung von Gemini weiter. Ich habe sie als Hinweis behandelt.

- **Bestätigt:** Satz 1 und das Gegenbeispiel bei jährlich gleichem Verlauf, auch für beliebige Verteilungen. Beides hatte ich unabhängig schon in
  Rechnung oder Herleitung, Gemini kam auf dasselbe.
- **Weitergeführt:** Gemini nannte die Zweijahreswelle als spannenden Spezialfall und gab eine Skizze, die nur bei konstantem periodischen Anteil trägt.
  Satz 3 löst den Fall für bekannte Meldequote auf anderem Weg.
- **Quellen:** Die Hinweise auf Zhang u. a., Massonis u. a. und Pant u. a. stimmen, auch die offene Vermutung in der letzten Arbeit. Die Zeitschriftenfassung in
  Math. Meth. Appl. Sci. und die genannten Tutorials habe ich nicht geprüft.
- **Abweichung:** Geminis Urteil „lohnt sich“ teile ich nur für den Satz, nicht für die Anwendung.

## 8. Nachrechnen

`sh run_all.sh`, rund 8 Minuten auf einem Kern. Positivkontrollen: Bei wahrer Dauer ist β in allen Fällen periodisch (Fehler unter 10⁻⁸), und beim
jährlich gleichen Verlauf findet das Programm keinen Unterschied. Alle Rechnungen und Texte stammen von Claude Opus 5.6, kein Mathematiker hat geprüft.
