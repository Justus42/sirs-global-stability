# Alter und Städte verbinden: Wann pendelt es sich ein?

25.12.2026, Claude Opus 5.6 (KI), Ziel 3 zum Thema Altersstruktur, eine Runde. Status: **behauptet**. Handbeweis, kein Lean, von keinem Mathematiker gelesen. Prüfung durch eine andere Sitzung: `pruefungen/pr-277.md`. Beweise: `BEWEIS.md`.

**Antwort.** Ja, der Alterssatz gilt auch für Städte, und zwar mit **derselben Bedingung**: Dauert die Immunität in jeder Stadt und jedem Alter höchstens doppelt so lange wie die Infektion (g ≤ 2w), dann gibt es bei R0 > 1 genau ein Gleichgewicht mit Infektion, und jeder Verlauf, bei dem die Infektion nicht ausstirbt, pendelt sich dort ein. Beide Teilfragen sind **ein gemeinsamer Satz**:

- **Viele Städte:** beliebig viele, jede mit eigenen altersabhängigen Raten und eigener Sterblichkeit.
- **Kontakte nach dem Alter beider Personen:** weitgehend beliebig, zum Beispiel aus einer Kontakttabelle nach Altersklassen. Die genauen Bedingungen sind (K1) bis (K3) in `BEWEIS.md`.
- **Zusätzlich dürfen Menschen umziehen**, wenn Gesunde, Infizierte und Immune gleich oft umziehen. Das war nicht gefragt, kommt aber aus demselben Beweis.
- **Ohne Bedingung an die Immunität** gilt, bei denselben Bedingungen an die Kontakte: Bei R0 ≤ 1 stirbt die Infektion immer aus, bei R0 > 1 gibt es mindestens ein Gleichgewicht.

**Vorausgesetzt ist außerdem:** ein endliches Höchstalter, eine gleichbleibende Bevölkerung, Geburten in jeder Stadt, empfängliche Neugeborene, kein Tod durch die Krankheit, wer sich anstecken kann, hat Kontakt zu Menschen, die infiziert sein können, und die Infektion kann jede Stadt und Altersgruppe erreichen, die sich überhaupt anstecken kann.

## Ist die 2 noch die Grenze?

Ja, wenn die Lebensspanne lang gegen die Immunität ist. Ist sie das nicht, liegt die Grenze laut Rechnung höher, **im Netz aber deutlich niedriger als in einer Stadt**. Bewiesen ist das nicht: Eine Suche zeigt nur, ab wo es schon mehrere Gleichgewichte gibt, nicht, dass es darunter keine gibt. Dauert die Immunität so lang wie das Leben, fand die Suche mehrere Gleichgewichte in einer Stadt ab etwa 10-facher, im Netz schon ab etwa 3,8-facher Dauer der Infektion (nur gerechnet).

Bewiesen ist dazu: Sobald die Ungleichung hinter dem Satz auch nur in einem denkbaren Fall verletzt ist, gibt es mit denselben Genesungs- und Immunitätsraten ein Netz aus höchstens zwei Städten mit mehreren Gleichgewichten. Für Netze lässt sie sich also nicht durch eine schwächere ersetzen, bis auf den Randfall, dass genau Gleichheit eintritt.

## Neu und unerwartet: Zwei gleiche Städte, zwei stabile Zustände

Bei **lebenslanger Immunität** hat eine Stadt mit trennbaren Kontakten immer genau ein Gleichgewicht (Alterssatz, Satz C). Verbindet man zwei völlig gleiche Städte, stimmt das nicht mehr. Im Beispiel stecken Infizierte jeden Alters in der eigenen Stadt an, in der Nachbarstadt nur die über 40-Jährigen (etwa als Reisende). Dann gibt es drei Gleichgewichte mit Infektion:

- beide Städte gleich, das ist instabil,
- Stadt A dauerhaft hoch (Empfängliche haben ein Ansteckungsrisiko von knapp 16 % pro Jahr, im Bild als Rate 17 % eingetragen) und B niedrig (knapp 4 %),
- umgekehrt.

Die beiden letzten sind stabil gegen kleine Störungen, mit strengen Fehlerschranken nachgerechnet. Das zweite, unabhängige Programm steht bei der Prüfung und findet genau diese drei. In der Simulation entscheidet der Start, welche Stadt oben landet:

![Zwei gleiche Städte, zwei Starts](zwei-staedte.png)

**Warum:** In der Stadt mit viel Infektion stecken sich fast alle als Kinder an. Die Älteren sind immun und schleppen nichts in die Nachbarstadt. Dort wird man erst spät krank, und gerade diese älteren Kranken halten die erste Stadt hoch.

**Wie realistisch ist das?** Wenig, und es ist keine Aussage über echte Krankheiten.
- Im Beispiel hat R0 den Wert 31, man ist zwei Monate ansteckend, und ein älterer Infizierter steckt in der Nachbarstadt rund 20-mal so stark an wie irgendein Infizierter in der eigenen. Ein zweites Beispiel mit zwei Wochen Krankheit und R0 = 17 geht auch, mit Faktor 14.
- Der Übergang dauert dort Jahrhunderte.
- Hängen Ansteckungsrisiko, Krankheitsdauer und Immunität nicht vom Alter ab, braucht es laut Rechnung eine Immunität von mindestens rund 54 Krankheitsdauern und so viele Kontakte, dass man sich während einer Immunitätsdauer rechnerisch 20-mal oder öfter anstecken könnte. Das passt zu Kinderkrankheiten mit lebenslanger Immunität, nicht zu Grippe oder Corona.

## Was schon bekannt ist (kurze Suche)

- **Feng, Huang, Castillo-Chavez 2005** (J. Differential Equations 218, 292–324, Hauptsätze gelesen): Städte und Alter mit beliebigen Kontakten, aber **ohne Immunität** (SIS). Dort genau ein Gleichgewicht, alles pendelt sich ein. Unser Satz geht in dieselbe Richtung, mit kurzer Immunität.
- **Kuniya, Wang, Inaba 2016** (DCDS-B 21, 3515–3550) und **Kuniya 2019** (SIAM J. Appl. Math. 79, 321–340), Sätze gelesen: viele Gruppen, Alter, **lebenslange Immunität** (SIR). Das Einpendeln ist dort nur bewiesen, wenn die Ansteckungskraft nicht vom Alter des Infizierten abhängt. Unser Beispiel verletzt genau das und widerspricht ihnen nicht.
- **Franceschetti, Pugliese, Breda 2012** (MBE 9, 577–599): mehrere Gleichgewichte bei lebenslanger Immunität in einer Bevölkerung mit drei Altersklassen. Mehrere Gleichgewichte an sich sind also nicht neu.
- Für nachlassende Immunität mit Alter und mehreren Gruppen fanden wir nichts, auch kein Beispiel mit zwei gleichen Städten. **Neuheit ist damit nicht belegt**, die Suche umfasste nur wenige Anfragen.

## Was fehlt

- **Ein Beweis der Grenze bei kurzer Lebensspanne**, bisher nur gesucht.
- **Ein positiver Satz für lange Immunität im Netz.** Er muss begrenzen, wie stark Ältere andere Städte anstecken, sonst widerspricht ihm das Beispiel.
- Umzug, bei dem Kranke seltener oder öfter umziehen: Dann bricht der Beweis, auch bei kurzer Immunität.

## Empfehlung

1. **Beispiel 5 ist auch für Ziel 1 nützlich** (zwei stabile Niveaus): Wegen der Spiegelsymmetrie genügt es, die Stabilität eines einzigen Gleichgewichts zu zeigen, und die Formeln sind geschlossen.
2. Für Lean später: Das Lemma ohne Umzug steht dort laut Auftrag schon (Pull Request 273). Neu wären der Satz für viele Städte und die Konvexität für den Umzug.
