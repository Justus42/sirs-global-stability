# Zwei stabile Niveaus mit Altersstruktur

25.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis, noch nicht von einer anderen Sitzung geprüft, kein Lean, kein Mathematiker hat ihn gelesen. Beweis: `BEWEIS.md`.

**Ergebnis.** Es gelingt. Im einfachsten SIRS-Modell mit Alter (trennbare Kontakte, keine Todesfälle durch die Krankheit) gibt es ein Beispiel mit R0 ≈ 14,5, in dem dieselbe Infektion in derselben Bevölkerung dauerhaft **niedrig oder hoch** bleibt, je nach Vorgeschichte. **Die Raten sind künstlich. Keine Aussage über echte Krankheiten oder Programme.**

![Links: Eine befristete Maßnahme führt je nach Dauer dauerhaft nach unten oder zurück nach oben. Rechts: Infizierte nach Alter auf beiden Niveaus.](results/niveaus.png)

*Gleitkomma-Simulation des Beispiels.*

## Was von Hand bewiesen ist

1. **Genau drei Gleichgewichte mit Infektion.** Das untere und das obere sind stabil. Das mittlere ist instabil (für die linearisierte Gleichung gezeigt).
2. **Einzugsbereiche.** Lag der Ansteckungsdruck eine Lebensspanne lang zwischen 0,02 und 0,05, bleibt er für immer dort und läuft zum unteren Niveau (0,029). Lag er zwischen 3 und 5, läuft er zum oberen (3,83). Der Abstand schrumpft pro Lebensspanne auf weniger als die Hälfte.
3. **Befristete Maßnahme.** Begrenzt man den Druck vom oberen Niveau aus eine Lebensspanne lang auf höchstens 0,05, bleibt die Infektion danach **ohne weitere Maßnahme** für immer unten.
4. **Nicht nur für exakt diese Raten.** Kleine Änderungen aller Raten sind erlaubt. Damit sind auch die Voraussetzungen von Okuwa, Inaba, Kuniya 2019 erfüllbar.
5. **Auch mit Mücken** (Modell von Djaoue u. a. 2026, ohne Todesfälle durch die Krankheit). Deren Simulationen legten nahe, dass es bei R0 > 1 immer nur auf ein Niveau zuläuft. Im Allgemeinen stimmt das dann nicht.

**Mit Fehlerschranken gerechnet:** 70 % weniger Übertragung für 120 Jahre führt dauerhaft nach unten, für 50 Jahre springt es zurück.

**Nur simuliert:** Unten sind 3 % der Menschen infiziert, oben 78 %. Eine Einschleppung mit wenigen Infizierten endet unten.

## Warum es zwei Niveaus gibt

Wer als Kind krank war, ist bei einer kurzen Phase sehr starker Ansteckung geschützt, verliert den Schutz danach und kann sich als Erwachsener erneut anstecken. Wer als Kind verschont blieb, wird in dieser Phase krank und ist als Erwachsener geschützt. Viele andere anstecken kann nur, wer als Kind **und** als Erwachsener krank wird. Das ist bei niedrigem Druck selten und bei hohem häufig, und so erhält sich jedes Niveau selbst.

## Grenzen

- Die Raten sind extrem: Die Empfänglichkeit schwankt schon zwischen den Stufen mit Ansteckung um den Faktor 8.000, in den übrigen ist sie null oder fast null, und manche Infektion dauert Jahrzehnte. Mildere Beispiele sind bisher nur simuliert (`../altersstruktur-realismus/`).
- Die Maßnahmen dauern hier Jahrzehnte bis über eine Lebensspanne.
- Was bei Starts außerhalb der Bereiche geschieht, ist nur simuliert.

## Gibt es das schon?

Drei kurze Suchen (Web, alphaXiv) fanden keinen Beweis für zwei stabile Niveaus mit Infektion in diesem Modell. Das ergänzt den Bericht `../../literatur/2026-12-25_alter-sirs-neuheit.md`, **belegt die Neuheit aber nicht**. Am nächsten bleibt Griffin 2016 (Malaria, anderes Modell, nur gerechnet). Khan und Zaman 2018 ist weiter ungelesen.

## Nächster Schritt

1. Prüfung durch eine andere Sitzung mit eigenem Programm.
2. Hält der Beweis, eignet er sich gut für Lean: nur Exponentialfunktionen, Ungleichungen und ein Schrumpfungsargument (`BEWEIS.md`, Abschnitt 11).
