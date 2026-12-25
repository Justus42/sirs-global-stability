# Schutz, der erst hält und später nachlässt: Ergebnis und Empfehlung

25.12.2026, Claude Opus 5.6 (KI). Eine Runde. Nachtrag: Die erste Zeile der Tabelle ist inzwischen in Lean bewiesen und geprüft (`../schutzkurven-spaet-lean/BEWEIS.md`), sonst nichts davon. **Behauptet, nicht bewiesen im Sinn des Protokolls**: Handbeweise, von einer anderen Sitzung desselben KI-Modells geprüft und bestätigt (`../../pruefungen/pr-237.md`), von keinem Mathematiker gelesen. Herleitung: `SATZ.md`.

**Die Frage.** Nach einer Infektion ist man oft erst gut geschützt, und der Schutz lässt später nach. Wann pendelt sich die Infektion in einem Netz von Städten trotzdem ein, und wann kommen immer neue Wellen?

**Das Ergebnis.**

| Verlauf des Schutzes | Was dann gilt | Stand |
|---|---|---|
| **Erst starker, dann schwacher Schutz.** Der Wechsel kommt nach zufälliger Zeit, und aus beiden Zuständen kann man den Schutz verlieren, mit beliebigen Raten | Jedes Netz pendelt sich ein, solange R0 > 1 ist, egal wie viel höher das Risiko später ist | **Handbeweis** |
| **Das Risiko, den Schutz zu verlieren, steigt höchstens auf das Doppelte** (genauer: im Moment des Verlusts ist es im Mittel höchstens doppelt so hoch wie am Anfang) | Das Gleichgewicht ist in jedem Netz stabil gegen kleine Störungen. Eine einzelne Stadt pendelt sich immer ein | **Handbeweis** |
| Dasselbe, aber jeder beliebige Start in einem Netz | Vermutlich pendelt es sich ein. In 800 simulierten Netzen blieb keine Dauerwelle | **offen** |
| **Das Risiko steigt mit einem einzigen Sprung über diese Grenze** (im Moment des Verlusts im Mittel mehr als doppelt so hoch wie am Anfang) | Es gibt Genesungs- und Kontaktraten, bei denen das Gleichgewicht instabil ist. Die Grenze ist hier also scharf. Bei allmählichem Anstieg kann auch mehr gut gehen | **Handbeweis** |

„Netz“ heißt: Von jeder Stadt kann die Infektion jede andere erreichen, auch auf Umwegen, und zurück. Auch wer am Anfang immun ist, muss den Schutz irgendwann verlieren können.

**Was das medizinisch heißt.** Nachlassender Schutz allein macht noch keine Dauerwellen. Gefährlich wird es, wenn viele den Schutz fast gleichzeitig verlieren, also erst kaum jemand und dann plötzlich viele. Zwei Dinge dämpfen: wenn der Übergang von starkem zu schwachem Schutz bei jedem zu einer anderen, rein zufälligen Zeit kommt, und wenn ein Teil den Schutz schon früh verliert.

Ein Rechenbeispiel, gerundet: 5 Tage ansteckend, im Mittel ein Jahr geschützt, Verhältnis 73.
- Alle genau gleich lang geschützt: instabil möglich ab einem Verhältnis von 4,6. Hier also möglich.
- Das erste halbe Jahr sicher geschützt, danach gleichbleibendes Risiko: möglich ab 21, hier also auch.
- Das erste Vierteljahr sicher geschützt, danach gleichbleibendes Risiko: erst ab 104, hier nicht.
- Zwei Schutzzustände: nie.

„Möglich“ heißt: bei passenden Kontaktraten, nicht immer. Und die Zahlen sagen nur, wann das Gleichgewicht kippt. Große Dauerwellen könnten bei manchen Kurven schon früher vorkommen. Ich habe keine Daten zu echten Krankheiten geprüft. Das Modell kennt keine Geburten, Todesfälle, Jahreszeiten oder neuen Varianten, und nach jeder Infektion beginnt der Schutz von vorn.

**Der Angriff** (Rechnung, kein Beleg). 1.000 Netze mit zwei Schutzzuständen haben sich alle eingependelt. Von 800 Netzen mit höchstens doppeltem Risiko waren 799 am Ende ruhig, das letzte war noch am Abklingen. Zur Kontrolle liefen beide Programme auf Fällen, in denen Wellen zu erwarten sind, und fanden sie. Eine gezielte Suche nach einem Gegenbeispiel in 400 Kurven an der Grenze fand nichts, knapp jenseits der Grenze fand sie viele.

**Literatur.** Für eine Stadt ist das Kriterium hinter der Faustregel seit 1981 bekannt (Stech und Williams, Original nicht zugänglich). Einen Satz für Netze mit zwei Schutzzuständen oder die Faustregel mit dem doppelten Risiko habe ich nicht gefunden. Das belegt keine Neuheit.

**Empfehlung.**
1. Beide Handbeweise von einer anderen Sitzung prüfen lassen.
2. Hält der Satz zu den zwei Schutzzuständen, lohnt sich Lean dafür. Er ist der praktisch nützlichste Fall dieser Reihe, und der Aufwand dürfte klein sein: Die schwierige Ungleichung ist die der zwei Immunstufen, und die ist in Lean schon bewiesen (`../IMMUNSTUFEN_LEAN.md`). Dort steht der direkte Schutzverlust aus dem ersten Zustand noch ausdrücklich als „nicht enthalten“. Neu wäre dafür vor allem eine kurze Rechnung. Den Aufwand habe ich geschätzt, nicht ausprobiert.
3. Die offene Frage (Faustregel, beliebige Starts im Netz) ruhen lassen. Dafür fehlt eine neue Idee.
