# Schutzkurven mit nie steigendem Verlustrisiko: Ergebnis und Empfehlung

24.12.2026, Claude Opus 5.6 (KI). Eine Runde, kein Lean. **Behauptet, nicht bewiesen im Sinn des Protokolls.** Herleitung: `SATZ.md`.

**Die Frage.** Bisher hatten wir einen Handbeweis für Schutzkurven, bei denen der Zufall bei jeder Genesung zwischen endlich vielen festen Verlustraten wählt. Gilt der Satz für **jede** Kurve, bei der das Risiko, den Schutz gerade jetzt zu verlieren, mit der Zeit nie steigt? Dot hat dafür einen Weg vorgeschlagen.

**Das Ergebnis: Ja, der Weg trägt.** Unter dieser Bedingung pendelt sich jedes Netz von Städten ein, bei allen Raten mit R0 > 1 und von jedem infizierten Start. Der Beweis ist vollständig ausgeschrieben, aber noch **ungeprüft**.

| Frage | Antwort |
|---|---|
| Stimmt Dots Fundstelle (Mao und Tian, Lemma 2.1)? | Ja. Ich habe Aussage und Beweis nachvollzogen. Das Lemma liefert genau das Stück, das bei uns nur vermutet war |
| Reicht es allein? | Nein. Dazu kommen ein bekannter Satz von Paley und Wiener und eigene Zwischenschritte, weil das Modell sich jetzt beliebig weit zurück erinnert |
| Darf ein Teil den Schutz sofort verlieren? | Ja |
| Darf ein Rest für immer geschützt bleiben? | Nein. Ohne Geburten gibt es dann kein Gleichgewicht mit dauerhafter Infektion. Auch im Mittel muss der Schutz endlich lange halten |
| Welche Starts sind erlaubt? | Jeder, bei dem auch die anfangs Immunen ihren Schutz irgendwann verlieren |

**Was das medizinisch heißt.** Erfasst sind Krankheiten, bei denen das Risiko, den Schutz zu verlieren, direkt nach der Genesung am größten ist und danach sinkt oder gleich bleibt. Nicht erfasst ist der umgekehrte Verlauf: erst einige Zeit guter Schutz, dann nachlassend. Nach meiner Einschätzung, ohne Daten dazu geprüft zu haben, ist gerade das bei vielen Infektionen der naheliegende Fall. Eine Phase völlig sicheren Schutzes kann, wie im letzten Bericht hergeleitet, das Gleichgewicht sogar instabil machen. Das Modell kennt keine Geburten, Todesfälle oder Jahreszeiten.

**Der Angriff** (Rechnung, kein Beleg). 1.600 zufällige Netze mit je drei Städten und solchen Kurven, die keine Mischung fester Raten sind, haben sich alle eingependelt, auch mit Starts bei fast null Infizierten. Einige brauchten sehr lange. Zur Kontrolle liefen 40 Netze mit einer Phase sicheren Schutzes, die schwangen alle weiter.

**Herkunft.** Idee und Fundstelle kommen von Dot, übermittelt von dir. Das Lemma stammt von [Mao und Tian](https://arxiv.org/abs/2611.24348), die es selbst auf ältere Arbeiten zurückführen. Die Ausführung ist von mir, Dots eigene Skizze kannte ich nicht. Einen solchen Satz für Netze habe ich in der Literatur nicht gefunden, das belegt keine Neuheit.

**Empfehlung.**
1. Den Beweis von einer frischen Sitzung prüfen lassen, dazu Dots Skizze danebenlegen. Zwei unabhängig ausgeführte Wege wären ein gutes Zeichen.
2. Kein Lean dafür. Der Aufwand für unendlich viel Gedächtnis wäre groß, der medizinische Gewinn klein.
3. Danach das Thema ruhen lassen. Offen bleiben Kurven, die die Bedingung der Vermutung erfüllen, deren Verlustrisiko aber zwischendurch steigt. Dafür trägt auch dieser Weg im Allgemeinen nicht.
