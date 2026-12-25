# Zwei Varianten im Städtenetz: Ergebnis der Erkundung

**Status: behauptet beziehungsweise vermutet, ungeprüft. Erkundung von Thema B, kein Lean.**

**Fortsetzung:** [ERGEBNIS-RUNDE-2.md](ERGEBNIS-RUNDE-2.md) mit einfacherem Beispiel und Empfehlung zu Lean. Wo beide Seiten abweichen, gilt die zweite.

Stand 24.12.2026, eine Runde. Nachtrag am selben Tag: Arbeit [12] im Volltext gelesen und eingearbeitet. **Nichts hier ist geprüft.** „Behauptet“ heißt: von mir hergeleitet, von niemandem gegengelesen. „Hinweis“ heißt: nur gerechnet.

## Ergebnis
1. **Verdrängung: ja, ein einfaches Kriterium gibt es** (behauptet, kurzer Beweis). Steckt Variante 1 auf jedem Weg (in jeder Stadt und zwischen den Städten) mindestens so stark an wie Variante 2 und dauert die Infektion mit ihr nirgends kürzer, dann verschwindet Variante 2 in allen Städten. Mindestens ein Vorteil muss echt sein, und Variante 1 muss vorhanden sein. Wie lange die Immunität hält, ist dafür egal. **Der Grundgedanke ist nicht neu:** Einen Spezialfall in einem verwandten Modell gibt es seit 2022 [12], siehe unten.
2. **Beide bleiben: ja, ein Kriterium gibt es** (behauptet). Kann jede Variante in das Gleichgewicht der anderen eindringen, bleiben beide in allen Städten. Hier wird unser Satz für eine Variante wirklich gebraucht.
3. **Dazwischen gibt es kein einfaches vollständiges Kriterium.** Es kann vom Start abhängen, wer gewinnt. Das ist ohne Immunität veröffentlicht [1, 2].
4. **Überraschung: „beide bleiben“ heißt nicht „es pendelt sich ein“.** Mit nachlassender Immunität können sich die Varianten dauerhaft abwechseln. Mit einer Variante ist das nach unserem Satz ausgeschlossen.

## Das Modell
Städte mit festen Kontakten, alle Raten dürfen je Stadt und Variante verschieden sein. Wer genesen ist, ist eine Zeit lang gegen **beide** Varianten immun (voller Kreuzschutz) und wird dann wieder empfänglich. Keine Geburten, Todesfälle, Jahreszeiten oder Zufälle.

## Das Beispiel zu Punkt 4
Zwei Städte, Infektion im Mittel eine Woche, R0 = 5 für beide Varianten. Variante 1 geht vor allem von Stadt 1 aus, Variante 2 von Stadt 2 (Verhältnis 4 zu 1). Die Immunität hält 200 Wochen in der Stadt, von der die Variante vor allem ausgeht, und 150 Wochen in der anderen.

![Zwei Varianten wechseln sich ab](dauerwellen.png)

- Das einzige gemeinsame Gleichgewicht ist instabil. Das ist exakt mit Brüchen nachgerechnet und zusätzlich von Hand hergeleitet (behauptet).
- Die Simulation zeigt danach einen Wechsel mit etwa 9,4 Jahren Periode. Jede Variante schwankt zwischen 0,005 % und 0,45 % Infizierten (Hinweis).
- Bei 160 statt 200 Wochen pendelt sich alles ein. Der Umschlag liegt hier bei einem Verhältnis von etwa 1,16.
- Mit **drei** Städten geht es sogar, wenn Infektions- und Immunitätsdauer überall gleich sind und nur die Kontakte sich unterscheiden (exakt gerechnetes Beispiel).
- Selten ist es trotzdem: Von den zufällig gezogenen gemeinsamen Gleichgewichten, die ohne Immunität stabil sind, kippten je nach Annahmen 0 bis etwa 7 %.

**Netzsatz und Eintrag 1 sind nicht betroffen.** Sie handeln von einer Variante. Man darf nur nicht behaupten, dass sie auch für mehrere Varianten gelten.

## Was schon bekannt ist
- **Eine Stadt:** Die Variante mit dem größeren R0 verdrängt die andere. Das ist für verwandte Modelle seit 1989 bekannt [9]. In einem öffentlichen Lean-Repo steht seit 21.12.2026 eine Fassung mit nachlassender Immunität, laut Beschreibung nur in der Nähe der Gleichgewichte [10].
- **Netze ohne Immunität (SIS):** sehr weit bearbeitet [1–4]. Verdrängung, Koexistenz und Abhängigkeit vom Start sind bewiesen.
- **Städte mit lebenslanger Immunität (SIR), Li u. a. 2022 [12]:** Menschen wandern zwischen den Städten, angesteckt wird nur vor Ort, mit Geburten und Todesfällen, beliebig viele Varianten.
  - *Zu Punkt 1, teilweise abgedeckt:* Eine Variante verdrängt die andere in allen Städten, wenn sie stärker ansteckt und gleich lange dauert, oder gleich stark ansteckt und länger dauert (Satz 3). Die Eigenschaften der Varianten müssen dort in allen Städten gleich sein. Nicht enthalten sind Unterschiede je Stadt, beide Vorteile zugleich, Ansteckung über Stadtgrenzen und nachlassende Immunität.
  - *Zu Punkt 2, nicht abgedeckt:* Bewiesen ist nur, dass nicht alle Varianten zugleich aussterben (Satz 2). Die Autoren schreiben selbst, dass ihre Methode mehr nicht hergibt.
  - *Zu Punkt 3, nur gestreift:* Ein größeres R0 allein reicht für ihren Beweis nicht. Bei zwei völlig gleichen Varianten hängt der Endstand vom Start ab, das ist nur simuliert.
  - *Zu Punkt 4, nicht abgedeckt:* Dauerwellen kommen nicht vor.
- **Netze mit nachlassender Immunität:** Einen fertigen Satz für zwei Varianten mit nachlassender Immunität und vollem Kreuzschutz habe ich **nicht gefunden**. Das heißt nicht, dass es keinen gibt.
- **Ausdrücklich offen:** Eindeutigkeit und Stabilität der Koexistenz bei wandernder Bevölkerung, ohne Immunität [5]. Als künftige Arbeit genannt: zwei Varianten mit Immunitätsverlust im Städtenetz [6].
- **Teilweiser Kreuzschutz (nur Literatur):** Schon in einer Stadt sind Koexistenz [7] und dauerhafte Wellen [8] beschrieben. Das wäre deutlich schwerer.

## Lücken
- Eine Suche genau nach solchen Dauerwellen hat ein Sicherheitsfilter gestoppt. Ich habe sie nicht umformuliert. **Ob der Effekt schon bekannt ist, ist also offen.** Die Arbeit [11] ist inzwischen gelesen, sie beschreibt einen anderen Mechanismus.
- Nachtrag 25.12.2026: Die Arbeit zu zwei Varianten in zwei Städten (SIR) [13] ist jetzt [ganz gelesen](../../literatur/2026-12-25_chen-wu-volltext.md). In einem verwandten Modell mit lebenslanger Immunität enthält sie Teile von Punkt 1 und ein Gegenstück zu Punkt 2, nichts zu Punkt 4.
- In [12] wird eine Arbeit genannt, die Bedingungen für das Nebeneinander mehrerer Varianten in Städten angibt, für Krankheiten mit Überträgern wie Mücken [14]. Nachtrag: inzwischen gelesen, ohne Immunität ein Gegenstück zu Punkt 2, siehe `../zwei-varianten-beide-bleiben/HERLEITUNGEN.md`, Abschnitt 10.

## Empfehlung zu Thema B
**Ja, aber klein und mit einer Vorbedingung.** Zuerst [13] lesen, möglichst auch [14] ([11] ist erledigt). *Nachtrag 25.12.2026: Beide sind gelesen, der Effekt aus Punkt 4 ist dort nicht beschrieben.* Ist der Effekt dort nicht beschrieben, lohnt genau ein Paket: der Satz „beide bleiben“ und das Beispiel mit zwei Städten als Kern, der Verdrängungssatz als Beigabe. Der Verdrängungssatz allein lohnt nach [12] nicht, denn er wäre nur eine Erweiterung von Bekanntem. Die ersten beiden Beweise sind kurz, das Beispiel lässt sich exakt nachrechnen. Praktischer Kern: Unterschiedlich lange Immunität kann allein dafür sorgen, dass Varianten sich über Jahre ablösen.
**Nicht** empfohlen: ein vollständiges Kriterium suchen oder teilweisen Kreuzschutz angehen. Ist der Effekt schon bekannt, würde ich B lassen. Den Vergleich mit Thema A macht der Koordinator.

## Literatur
*Volltext, wesentliche Teile gelesen:* [1] Ye, Anderson, Liu, arXiv 2111.07507. [2] Ye u. a., arXiv 2111.06538. [3] Anderson, Ye, arXiv 2210.11044. [4] Doshi, Mallick, Eun, arXiv 2104.10872. [5] Doumatè, Issa, Salako, arXiv 2308.10348. [6] Poletto u. a. 2013, PLoS Comput Biol, 10.1371/journal.pcbi.1003169. [7] Gutierrez u. a., medRxiv 10.64898/2026.08.03.26359614. [8] Gavish, arXiv 2412.07536.
*Volltext ganz gelesen (nicht im Repo):* [12] Li, Wang, Xu, Rong 2022, Math Biosci Eng 19(5), 4690–4702, 10.3934/mbe.2022218. [11] Zhang 2016, „Epidemic cycling in a multi-strain SIRS epidemic network model“, Theor Biol Med Model 13:14, 10.1186/s12976-016-0040-7.
*Nur Kurzfassung, Beschreibung oder Titel:* [9] Bremermann, Thieme 1989. [10] facebookresearch/atlas-lean, PR 58524 (Code nicht gelesen). [13] (inzwischen ganz gelesen) „Effects of host migration and travel loss on strain competition in a two-patch SIR model“, J Math Biol 2026, 10.1007/s00285-026-02397-z. [14] Qiu, Kong, Li, Martcheva 2013, J Math Anal Appl 405, 12–36, 10.1016/j.jmaa.2013.03.042 (inzwischen in den einschlägigen Teilen gelesen).

Rechenwege und Zahlen: [HERLEITUNGEN.md](HERLEITUNGEN.md), Programme im Ordner `code/`.
