# Nachtrag: geänderte Aussage in Pull Request 350

27.12.2026, Claude Opus 5.6 (KI), dieselbe Sitzung wie `BERICHT.md`.
Geprüfter Kopf: **`cfa1c2e`**, `ShortStatement.lean` (sha256 beginnt mit `a8d4814e`), `AUSSAGE.md` (`7eb5488d`), `BEWEIS.md` (`37530a48`), verglichen mit `73ebbc2`.

**Urteil: Die geänderte Aussage passt, die nötige Änderung aus dem Bericht ist umgesetzt.** Es bleibt eine kleine Ergänzung im Klartext, siehe unten. Die Lean-Beweise habe ich **nicht** geprüft. Das macht eine dritte Sitzung, weil die Zahlenfassung und ein Hilfssatz von mir stammen.

- **`LowLevelTheorem`, `LowTransmissionTheorem`, `LowLevelNumbers`:** unverändert.
- **`LowTransmissionNumbers`:** ist jetzt die vorgeschlagene Fassung, für jedes γ₀ ≥ 365/14 höchstens 3/2·γ₀. 3/2 ist eine reelle Zahl und wird nicht gerundet (in Lean nachgesehen). Der Satz hat damit auch für Infektionen unter 9,4 Tagen Inhalt.
- **`ShortExampleTheorem`:** verlangt jetzt zusätzlich, dass es ein höheres Alter mit kleinerer Empfänglichkeit gibt. Lean verlangt das nur für ein Paar von Altern, für sich genommen könnte es also eine bloße Ausnahmestelle sein. Das Beispiel in `BEWEIS.md` hat den Unterschied wirklich: 1 bis zum Alter 2, danach 0,9. Es liegt außerhalb der Sätze A und C. Meine Rechnung dazu (ohne Fehlerschranken, nur ein Hinweis): R0 = 1,35 und ein Gleichgewicht.
- **`BEWEIS.md`:** Die Ergänzungen zu R0 ≤ K/γ₀, zum kurzen letzten Abschnitt und zu den Zahlen (13,63 gegen 13,04) stimmen.
- **Technik:** `ShortMain` baut bei mir, `source_check.py` läuft durch, die fünf Sätze haben die Typen der Aussagen und nur die drei üblichen Axiome. Das ersetzt die Prüfung des Beweises nicht.

## Ergänzung im Klartext

Der Absatz „Was 1,5·γ₀ heißt“ in `AUSSAGE.md` ist einzeln zitiert falsch, weil die Zahlen 14 Tage und 6 Monate darin fehlen. **Der Fehler stammt aus meinem Vorschlag in `BERICHT.md`, Abschnitt 5.** Bei kürzerem Schutz ist die erlaubte Grenze kleiner als 1,5, bei γ₀ = 3δ₀ zum Beispiel 1,18. Außerdem fehlen die trennbaren Kontakte. Richtig ist:

> Die Infektion dauere in jedem Alter im Mittel höchstens 14 Tage und der Schutz mindestens 6 Monate, die Kontakte seien trennbar. Man denke sich eine Bevölkerung ohne Schutz, in der alle so empfänglich sind wie die empfänglichste Altersgruppe und die Infektion in jedem Alter so lange dauert wie die längste. Steckt ein Infizierter dort höchstens etwa 1,5 andere an und ist das wirkliche R0 größer als 1, gibt es genau ein Dauerniveau.
