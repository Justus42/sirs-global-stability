# Unabhängige Gegenlese: Eintrag 3 (kurze Infektion) und gewöhnliches SIRS

*Zwischenstand nach Block A und Block B (vor dem Lesen vorhandener Prüfberichte).*

**Geprüfter Stand:** `github.com/Justus42/sirs-global-stability`, Branch `main`, Commit `7f6d791` (HEAD beim Klonen `fb6a716`, Differenz betrifft nur `pruefungen/schutzverlauf-sirs-lean-aussage/`).
**Modell:** Antigravity (genaue Modellkennung im Systemprompt nicht genannt).
**Lean-Toolchain:** In dieser Umgebung nicht installiert (`lean`/`lake` fehlen); Lean-Code nur statisch gelesen, nicht kompiliert und `#print axioms` nicht selbst ausgeführt.
**Vorhandene Prüfberichte:** noch nicht gelesen.

## Vorläufiges Urteil

- **Block A:** **stimmt** (mit kleinen Text-Ungenauigkeiten; Lean nicht selbst gebaut).
- **Block B:** **stimmt mit Lücken** (Lemma 1, Lemma 2, Satz 1 und die Beispiele 1–3 sind mathematisch richtig und vollständig geprüft; Folgerung 2 ist im Kern richtig, aber die Übernahme aus `schutzverlauf-klasse/SATZ.md` Abschnitte 3–6 lässt mehrere kleinere Beweisschritte/Voraussetzungen implizit bzw. unvollständig formuliert, insbesondere Schritt (i) `S > 0`, das Ausformulieren von (iv) `lim inf F_i > 0` im Netz, die Stetigkeit/Rechtsstetigkeit von `F` bei `t = 0` sowie das Abklingen der Anfangsterme `S_init(t) → 0`).

*(Details werden nach dem abschließenden Abgleich mit den vorhandenen Prüfberichten in den endgültigen Bericht, höchstens 3 Seiten, gefasst.)*
