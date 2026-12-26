# Läuft die Welle im Tudor-Beispiel wirklich ewig?

26.12.2026 (Berlin), Claude Opus 5.6 (KI), eine Runde, kein Lean. Status: **behauptet**. Von keinem Mathematiker gelesen. Gegenlese durch eine andere Sitzung: `pruefungen/pr-302.md`. Beweise: `BEWEIS.md`.

**Antwort: Ja, alle drei Stufen gelingen.** In beiden Beispielen mit drei Altersgruppen und lebenslanger Immunität gibt es eine Dauerwelle, sie ist stabil, und viele Starts laufen nachweislich auf sie zu. Das war bisher nur simuliert.

| Stufe | Ergebnis | Beispiel 1 | Beispiel 2 (alle Raten positiv) |
|---|---|---|---|
| 1. Es gibt eine Welle, die sich exakt wiederholt | **gelungen**, zwei Rechenwege mit strengen Fehlerschranken | Abstand 0,2422, Infizierte in Gruppe 3 zwischen 0,026 % und 0,600 % | Abstand 0,2401, zwischen 0,030 % und 0,567 % |
| 2. Sie ist stabil | **gelungen** | kleine Abweichungen schrumpfen je Umlauf auf rund 95 % | ebenso |
| 3a. Ein angegebener Startbereich, ohne Ausnahme | **gelungen**, sogar stärker als gefragt: Jeder dieser Starts läuft auf dieselbe Welle | ja | ja |
| 3b. Fast jeder Start mit Infektion schwankt für immer, und die Infektion stirbt nicht aus | **gelungen**, Handbeweis | ja | **offen**: Es fehlt, dass es nur ein Gleichgewicht mit Infektion gibt |

Zeiteinheit ist etwa eine mittlere Lebensdauer. Bei 70 Jahren wären das rund 17 Jahre von Welle zu Welle.

![Zwei Starts laufen auf dieselbe Welle](dauerwelle.png)

*Bild: Simulation zu Beispiel 1, beide Starts liegen im bewiesenen Bereich.*

**Was der Bereich in 3a ist:** eine schmale Röhre, die von kleinen Wellen nahe am Gleichgewicht (ein Viertel des Ausschlags) bis zum Doppelten reicht. In der Dicke sind es ± 2 % bei den Empfänglichen und ± 4 % bei den Infizierten. Dazu ein Quader um einen Punkt der Welle, in dem alle sechs Größen um ± 2 % schwanken dürfen.

**Was offen bleibt:**
- Ob **fast jeder** Start auf **dieselbe** Welle läuft. Bewiesen ist für Beispiel 1 nur, dass fast jeder ewig schwankt. Die fünf Starts aus Pull Request 293 taten es in der Simulation.
- „Fast jeder“ heißt: Die Ausnahmen haben zusammen Volumen null. Es gibt sie, zum Beispiel das Gleichgewicht selbst.
- **Keine Aussage über echte Krankheiten.** Die Raten sind künstlich, die Ansteckungszeit wäre bei 70 Jahren Lebensdauer rund acht Monate lang.

## Gibt es das schon?

**Für unser Modell nichts gefunden, Verwandtes schon.** Begrenzte Suche (Websuche, alphaXiv, die Listen aus `pruefungen/tudor-1985.md`), kein Beleg für Neuheit.

| Arbeit | Lesestand | Was sie zeigt |
|---|---|---|
| **Kuniya und Inaba 2023**, 10.3934/mbe.2023581 | Volltext in Auszügen (Einleitung, Annahmen, Hauptsatz, Schluss) | SIR mit **stetigem** Alter und lebenslanger Immunität, besondere Ansteckungskurve. Für einen kritischen Wert eines Parameters zweigt eine periodische Lösung vom Gleichgewicht ab (Hopf-Verzweigung). **Dass Alter allein in SIR Dauerwellen erzeugt, ist damit nach ihrer Angabe im Grundsatz bewiesen** (ihren Beweis habe ich nicht nachgerechnet), für kleine Wellen nahe dem kritischen Wert. Dass die Welle stabil ist, zeigen sie nur in der Simulation. Laut Einleitung war die Existenz im Modell von Thieme bis dahin offen. Einen einfacheren Fall hatte Kuniya schon 2019, nächste Zeile |
| Kuniya 2019, 10.1016/j.aml.2018.12.010 | Volltext in Auszügen | schon vorher dasselbe Vorgehen: SIR mit stetigem Alter, Ansteckungsfähigkeit in einem einzigen Alter gebündelt. Satz 3.1 gibt eine Bedingung, unter der eine periodische Lösung vom Gleichgewicht abzweigt |
| Thieme 1991, Andreasen 1992/95 | siehe `pruefungen/tudor-1985.md` | instabiles Gleichgewicht bei stetigem Alter, Welle vermutet oder simuliert |
| Kuniya u. a., Mehrgruppenmodell mit Verzögerung, hdl 20.500.14094/0100497694 | nur überflogen | Dauerwellen durch verzögerte Verhaltensänderung, nicht durch Alter |
| Li, Song, Zhang, Zhou 2026, arXiv 2610.29062 | Abstract und Einleitung | SIS-Modell im Raum, periodische Lösungen über Hopf-Verzweigung |

Einen Beweis mit Fehlerschranken für eine Dauerwelle in einem SIR- oder SIRS-Modell mit Altersgruppen habe ich nicht gefunden. Nicht erreichbar war Hethcote und Levin 1989 („Periodicity in Epidemiological Models“).

**Neu wäre also höchstens:** feste Zahlen statt eines kritischen Werts, eine große statt einer kleinen Welle, der Nachweis der Stabilität und der Startbereich. **Nicht neu ist der Satz „Altersstruktur kann Dauerwellen erzeugen“.**

## Aufwand für Lean (Einschätzung, nicht ausprobiert)

| Ziel | Aufwand | Grund |
|---|---|---|
| Gleichgewicht ist nicht stabil, Tudors Vermutung ist in dieser Hälfte falsch | **klein**, ein Auftrag | endliche Rechnung mit Brüchen, ähnliche Beweise stehen schon im Repo |
| Satz 4, fast jeder Start | **mittel bis groß** | Der Satz über stabile Mannigfaltigkeiten fehlt meines Wissens in Mathlib und müsste erst bewiesen werden |
| Sätze 1 und 2, die Welle | **groß**, mehrere Runden, Ausgang unsicher | Man braucht Fehlerschranken für Differentialgleichungen in Lean. `native_decide` ist nach Protokoll verboten, die Rechnung (400 Schritte, Ordnung 44) müsste also im Lean-Kern laufen und vorher stark verkleinert werden |
| Satz 3, der Startbereich | **derzeit nicht machbar** | rund 5 Minuten Rechenzeit in schnellem C++, im Lean-Kern um viele Größenordnungen zu langsam |

**Empfehlung:** in Lean höchstens die erste Zeile. Die Welle selbst bleibt besser ein Handbeweis mit zwei unabhängigen Programmen.

## Aufwand für nachlassende Immunität

- **Drei Altersgruppen:** Die Welle übersteht einen Verlust der Immunität, wenn er langsam genug ist (Satz 5). In einer groben Suche musste der Schutz aber mindestens rund zehn Lebensspannen halten. Das ist kein sinnvolles Beispiel.
- **Die Beispiele mit 10, 5 und 2 Jahren Schutz** (`../altersstruktur-lange-immunitaet/`): Hier hängt der Zustand von einer ganzen Kurve über dem Alter ab, die Programme von hier passen nicht. Meine Einschätzung:
  - *Stufe 1, es gibt eine Welle:* **mittel**, ein bis zwei Runden. Gesucht ist nur eine periodische Funktion J(t). Man kann sie als Fourierreihe ansetzen und den Fehler abschätzen.
  - *Stufe 2, sie ist stabil:* **groß**, unsicher. Man muss unendlich viele Richtungen zugleich abschätzen.
  - *Stufe 3:* der Weg über „fast jeder Start“ braucht dort einen anderen Begriff, weil es kein Volumen gibt. „Offene und dichte Menge“ könnte gehen.

  Wenn es weitergeht, dann mit Stufe 1 am Beispiel mit 5 Jahren Schutz, dort ist der Ausschlag der Welle am kleinsten.

## Für die Gegenlese

1. Sätze 1 und 2 mit einem eigenen Programm, am besten mit einem anderen Verfahren (Fourierreihe oder eine fertige Bibliothek). Das zählt nach Protokoll als zweites Programm, denn `orbit.py` und `region.cpp` sind beide von mir.
2. `region.cpp`: Rundung, Restglied, Abschneiden der Polynome, der Schritt auf den Schnitt.
3. In `BEWEIS.md` die Schritte 1 und 4 zu Satz 4.
