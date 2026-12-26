# Zwei Varianten mit teilweisem Kreuzschutz in einer Stadt

Erkundung vom 26.12.2026, eine Runde, kein Lean. Auftrag: Justus, 26.12., Frage 3. Claude Opus 5.6. **Status: behauptet.** Eine andere
Sitzung hat gegengelesen (`pruefungen/pr-305.md`), diese Fassung enthält ihre Änderungen. Die Beweise stehen in [HERLEITUNGEN.md](HERLEITUNGEN.md), die Rechnungen in `code/`. Simulationen sind Hinweise, keine Belege.
Es geht nur um das Verhalten der Modelle, nicht um echte Erreger. Daraus folgt keine Empfehlung für Impfprogramme.

## 1. Urteil

**Lohnt sich, als kleines Paket nach dem Eintrag zur Altersstruktur.** Zwei Sätze sind mit kurzen Beweisen praktisch fertig, beide habe ich so
nirgends gefunden. Die Suche hat aber Lücken (Abschnitt 5).

1. **Eine Variante, die nicht eindringen kann, verschwindet, egal welche zuerst da war** (Satz 2, Verlaufs-Modell). Kann Variante 2 nicht in das
   Gleichgewicht von Variante 1 eindringen, stirbt sie bei jedem Start aus, bei dem Variante 1 vorhanden ist, auch wenn sie viel häufiger ist.
   Können beide eindringen, bleiben beide. Das ist im Verlaufs-Modell nur skizziert. Im Status-Modell gilt beides unter Bedingung (W), außerhalb davon ist es offen.
2. **Im einfacheren der beiden Standardmodelle pendelt sich alles ein** (Satz 1), solange sich die Schutzdauern gegen die beiden Varianten
   nicht extrem unterscheiden.
3. **Im genaueren Modell kann der Start aber entscheiden, ob danach Ruhe herrscht oder Wellen ohne Ende** (nur gerechnet). Beide Varianten bleiben in beiden Fällen.

## 2. Antworten auf die Fragen

| Frage | Antwort | Stand |
|---|---|---|
| Wann bleiben beide? | Wenn jede in das Gleichgewicht der anderen eindringen kann | Status-Modell: Satz 1, nur unter (W). Verlaufs-Modell: nur skizziert |
| Wann verdrängt eine die andere? | Wenn genau eine eindringen kann, bleibt nur diese. Voraussetzung: Der Schutz gegen die andere lässt nach, oder es gibt Geburten | Satz 1 unter (W). Verlaufs-Modell: Satz 2 und Folgerung 3 |
| Kann es sein, dass keine bei der anderen eindringen kann? | Nein. Ausnahme: gleich starke Varianten mit vollem, im Status-Modell zugleich lebenslangem Kreuzschutz | kurzer Beweis |
| Hängt es von der Reihenfolge ab, **wer** bleibt? | Nein, soweit bewiesen | Status-Modell unter (W). Verlaufs-Modell, wenn höchstens eine eindringen kann. Können beide eindringen: Skizze. Status-Modell ohne (W): offen |
| Hängt es vom Start ab, **wie** es weitergeht? | Im Verlaufs-Modell ja: Ruhe oder Dauerwelle | Numerik, zwei Lösungsverfahren |
| Wann pendelt es sich ein? | Status-Modell: unter (W) immer. Verlaufs-Modell: nicht immer | Satz 1; Instabilität hier Numerik, in verwandten Modellen veröffentlicht |

Voraussetzungen: gleichmäßig durchmischte Stadt, konstante Raten, kein Zufall. Zweitinfektionen sind gleich ansteckend und dauern gleich lange
wie Erstinfektionen. Deutlich verstärkte Empfänglichkeit nach der ersten Infektion ist durch Punkt 1 nicht gedeckt.

## 3. Die zwei Modelle

- **Status-Modell** (einfachstes sinnvolles Modell, vier Größen): Gezählt wird je Variante, wer für sie empfänglich und wer mit ihr infiziert ist.
  Eine Infektion mit der einen macht mit einer festen Wahrscheinlichkeit auch gegen die andere immun. Es ist das Modell von Gutierrez u. a.
  (August 2026), der Ansatz stammt von Gog und Swinton (2002). Schwäche: Der Schutz gegen die andere Variante beginnt schon während der Infektion
  zu schwinden. Sinnvoll ist es nur, wenn der Schutz viel länger hält als die Infektion.
  Auch bei vollem Kreuzschutz ist es deshalb **nicht** unser bisheriges Modell: Lässt der Schutz nach, bleiben dort zwei gleiche Varianten beide.
- **Verlaufs-Modell** (acht Gruppen): Gezählt wird, welche Varianten jemand schon hatte. Wer nur eine hatte, steckt sich mit der anderen
  seltener an. Das ist der übliche, aufwendigere Standard.
  Den Verlust des Schutzes rechne ich auf zwei Arten: jeder Schutz geht einzeln verloren, oder alles auf einmal.

Voller Kreuzschutz (unsere bisherigen Sätze) ist im Verlaufs-Modell der Randfall mit relativer Empfänglichkeit 0.

## 4. Beispiel: gleiche Zahlen, zwei Ausgänge

![Zwei Verläufe mit gleichen Raten](zwei-rhythmen.png)

Links startet das Modell nahe am Gleichgewicht, rechts sind anfangs nur die mit Variante 2 Infizierten auf ein Zehntel gesenkt.
Alle Raten sind gleich, und jede Variante kann in das Gleichgewicht der anderen eindringen.
Rechts schwankt Variante 2 dauerhaft um etwa das 120-Fache, eine Welle dauert rund 137 Infektionsdauern.

Einordnung:
- Das Beispiel ist künstlich: Schutz gegen Variante 1 hält 60 Infektionsdauern, gegen Variante 2 dagegen 2.500, und Variante 1 schützt fast gar nicht gegen Variante 2.
  In der Welle ist zeitweise nur etwa einer von einer Million mit Variante 2 infiziert. In einer echten Stadt könnte sie dann zufällig aussterben.
- Die Ruhe selbst ist dort stabil (Eigenwerte, Gleitkomma). Die Welle bestätigen zwei Verfahren mit verschieden geschriebenen Gleichungen.
  Die Gegenlese hat sie unabhängig nachgerechnet, auch als geschlossene Bahn. Ein strenger Nachweis ist das nicht.
- Selten: Bei mäßigen Raten (Schutz 26 bis 520 Infektionsdauern, Infektionsdauern höchstens Faktor 2 verschieden, R0 unter 20) war das gemeinsame Gleichgewicht
  in 0 (einzelner Verlust) und 5 (Verlust auf einmal) von je rund einer Million Ziehungen instabil. Die Quote hängt an der Ziehung. Wie oft Ruhe und Welle nebeneinander
  vorkommen, habe ich nur gezielt am Rand der Instabilität gesucht: 2 von 24 Fällen bei einzelnem Verlust, 5 von 16 bei Verlust auf einmal.
- Dass Ruhe und Welle nebeneinander vorkommen, ist nicht neu: Niu u. a. zeigen es (August 2026, numerisch), wenn die erste Infektion **empfänglicher** macht.
  Gavish (August 2026) erwähnt es in der Diskussion und zeigt im Beispiel eine kleine neben einer großen Welle, wenn Zweitinfektionen einen Übertragungsvorteil haben. Neu wäre höchstens: Es geht auch mit reinem Schutz.

**Test von Satz 2:** 946 zufällige Parametersätze mit Eindringzahl 0,9 bis 0,999, je vier Zufallsstarts, beide Arten des Schutzverlusts. Variante 2 starb in allen aus.

## 5. Was bekannt ist

| Arbeit | Modell | Bewiesen | Nur gerechnet oder offen |
|---|---|---|---|
| Gutierrez u. a. 2026, medRxiv [10.64898/2026.08.03.26359614](https://doi.org/10.64898/2026.08.03.26359614) | Status, nachlassend | genau ein gemeinsames Gleichgewicht, genau bei gegenseitigem Eindringen; **lokal** stabil (Rechnung als „langwierig“ bezeichnet, nicht ausgeführt) | globales Verhalten kommt nicht vor |
| Gog, Swinton 2002, [10.1007/s002850100120](https://doi.org/10.1007/s002850100120), nur Abstract | Status, vier Varianten | laut Abstract keine Dauerwellen, für keine Parameter | Volltext nicht gelesen |
| Dawes, Gog 2002, [10.1007/s00285-002-0163-9](https://doi.org/10.1007/s00285-002-0163-9), nicht gelesen | vier Varianten, Status und Verlauf im Vergleich | – | laut Übersicht von Kucharski u. a. ([PMC4698306](https://pmc.ncbi.nlm.nih.gov/articles/PMC4698306/)) im Status-Modell keine Wellen |
| Johnston, Pell, Rubel 2023, [arXiv 2306.15011](https://arxiv.org/abs/2306.15011) | gemerkt wird nur die letzte Infektion, Schutz nur in eine Richtung | genau ein gemeinsames Gleichgewicht; global nur für ein verkürztes 2D-Modell (ε = 0 und 1) | volles Modell ausdrücklich offen |
| Chung, Lui 2016, zitiert nach Gavish | Verlauf, lebenslang | – | Satz 1.2 widerspricht laut Gavish 2024 seinem Ergebnis |
| Gavish 2024, [arXiv 2412.07536](https://arxiv.org/abs/2412.07536) | Verlauf, lebenslang | Gleichgewicht eindeutig; instabil entlang einer Kurve bei kleiner Sterberate | **Vermutung (S. 7):** kein gemeinsames Gleichgewicht außerhalb des gegenseitigen Eindringens, für jede Sterberate. **Folgt aus Satz 2**, falls er stimmt |
| Gavish 2024, [arXiv 2405.09813](https://arxiv.org/abs/2405.09813) | Verlauf, nachlassend (alles auf einmal), dasselbe Modell | bei sehr großem R0 der einen und genügend großem R0 der anderen Variante: Gleichgewicht eindeutig und **lokal** stabil | globale Stabilität ausdrücklich offen (S. 9) |
| Gavish 2026, [arXiv 2608.13995](https://arxiv.org/abs/2608.13995) | Verlauf, keine Zweitinfektion mit Variante 1 | Instabilität bei Übertragungsvorteil der Zweitinfektion | kleine neben großer Welle (Abb. 6). Ruhe neben großer Welle nur als Satz in der Diskussion (S. 23). Wellen auch mit nachlassendem Schutz |
| Niu u. a. 2026, [arXiv 2608.14203](https://arxiv.org/abs/2608.14203) | Verlauf, nachlassend | – | Ruhe neben Welle, bei verstärkter Empfänglichkeit |
| Gavish, Rabiu 2023, [arXiv 2311.11318](https://arxiv.org/abs/2311.11318) | Verlauf, nachlassend | **zurückgezogen**, nicht verwenden | die Autoren verweisen auf Gavish, SIAM J. Life Sci. 1(3), 420–443, 2026 |

Die arXiv-Arbeiten und Gutierrez u. a. kenne ich aus längeren Volltextauszügen, nicht Seite für Seite.

**Lücken**
- **Gavish 2026 in SIAM J. Life Sci. ([10.1137/25M1826160](https://doi.org/10.1137/25M1826160)) ist nicht gelesen** und am wichtigsten: Auf diese Arbeit verweisen die Autoren
  der zurückgezogenen Arbeit zu nachlassendem Schutz. Eine Suche nach dieser Arbeit hat der Sicherheitsfilter am 26.12.2026 gestoppt ([bio]). Ich habe sie nicht umformuliert.
- Gog und Swinton kenne ich nur als Abstract, Dawes und Gog nur aus der Übersicht. Ein globaler Beweis für zwei Varianten könnte dort oder in Lehrbüchern stehen.
- Ob Gavish seine Vermutung in der Zeitschriftenfassung selbst bewiesen hat, habe ich nicht geprüft.

## 6. Zwei offene Fragen

1. **Pendelt sich das Status-Modell auch ohne Bedingung (W) immer ein, und stirbt dort immer aus, wer nicht eindringen kann?** (W) versagt nur, wenn der Schutz gegen die eine Variante viel länger hält als gegen die andere und beide
   stark kreuzschützen. Bei Kreuzschutz ½ in beide Richtungen genügt ein Verhältnis der Schutzdauern bis knapp 14. Außerhalb von (W) liefen alle Testläufe ins Gleichgewicht: meine 150, in denen beide
   bleiben, und je 400 der Gegenlese für Bleiben und Aussterben.
   *Verständlich gesagt:* Kann sehr ungleich langer Schutz allein Dauerwellen machen? *Aufwand:* ein Thread, eine Runde. Erfolg offen.
2. **Gibt es im Verlaufs-Modell mit reinem Schutz beweisbar Ruhe und Dauerwelle bei gleichen Raten?** *Verständlich gesagt:* Kann eine vorübergehende Störung den Rhythmus zweier
   Varianten dauerhaft ändern, ohne dass sich an den Raten etwas ändert? *Aufwand:* Stabilität der Ruhe leicht (exakte Brüche). Die Welle braucht Fehlerschranken über einen ganzen Umlauf, vermutlich zwei bis drei
   Runden und zwei unabhängige Programme.

## 7. Vorschlag

1. Den SIAM-Artikel von Gavish beschaffen. Danach die Neuheit neu bewerten.
2. Nach dem Eintrag zur Altersstruktur: **Satz 2 in Lean** (eine Ungleichung, geschätzt ein Thread), dann Satz 1 (geschätzt ein bis zwei Threads).
3. Frage 1 nur nebenbei, Frage 2 vorerst nicht.

„Beide bleiben“ im Verlaufs-Modell ist auf Papier Standard, in Lean aber mehr Arbeit. Mehrere Städte habe ich nicht betrachtet.
