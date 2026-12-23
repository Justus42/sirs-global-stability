# Gegenlesen von Titel und Abstract durch Gemini 4 Neon

Zusammenfassung von Claude Opus 5.6, der Sitzung, die die Palomar-Texte geschrieben hat. Den vollen englischen Wortlaut hat Justus am 23.12.2026 im Projektchat übergeben, er liegt nicht im Repo.

- **Wer:** Gemini 4 Neon (Google), 23.12.2026.
- **Gelesen:** nur Titel und Abstract (`project.description`) am Stand `6432012`. Kein Lean, keine Beweise, keine anderen Texte, keine Literatur. Das neue Abstract hat es nicht gelesen.
- **Gesamturteil dort:** klar, zurückhaltend und ehrlich, aber für ein mathematisches Register nicht genau genug.

„Stimmt“ heißt: an `lean/Challenge.lean` nachgesehen.

| Befund | Nachgeprüft | Folge |
|---|---|---|
| g(0) = 0 fehlt | Stimmt (`IsSaturating.zero`) | ergänzt |
| Impf- und Geburtenrate nichtnegativ | Stimmt | ergänzt |
| Gleichungen, Zufluss, Impfung, Ansteckungsterm, keine Wanderung | Stimmt, fehlte | Gleichungen stehen jetzt im Abstract |
| Städte mit Geburten brauchen eine positive Sterberate | Im Modell immer erfüllt: μS ist zugleich Geburten- und Sterberate | durch die Gleichungen klar, eigens gesagt |
| Städte mit und ohne Geburten im selben Netz | Erlaubt, die Bedingung gilt je Stadt | durch „where muS_i = 0“ ausgedrückt, also je Stadt |
| „every solution“ ist zu weit | Stimmt, gemeint sind zulässige Starts | „admissible“ definiert und benutzt |
| Lösungen für alle t ≥ 0, bleiben nichtnegativ | Stimmt, ist bewiesen und fehlte | ergänzt |
| R0 nicht definiert, „Lyapunov stable“, Start mit Infektion in mindestens einer Stadt | Stimmt | ergänzt |
| Endemisches Gleichgewicht: positiv in jeder Stadt oder nur nicht null? | Die Aussage in Lean sagt nur „mit Infektion“ | „exactly one admissible equilibrium with infection“ |
| Eindeutigkeit des krankheitsfreien Gleichgewichts nur vorausgesetzt | Lean sagt sie nicht eigens. Sie folgt für zulässige Zustände: Jede zulässige Lösung ohne Infektion konvergiert nach `ThresholdLaw` dorthin, auch eine ruhende | nicht eigens ins Abstract, damit es nicht länger wird |
| Stufenmodelle zu knapp | Stimmt | Übergänge, Sterberaten, Irreduzibilität und Start ergänzt, nummeriert |
| „recovery rate“ sei bei Zwischenstadien falsch | **Trifft nicht zu.** Im Modell genesen Menschen aus jedem Stadium direkt | nicht übernommen, aber „recovery from every stage“ klarer gesagt |
| Gewichte und Glieder der Funktion V unbenannt | Stimmt | Formel der Glieder und das zusätzliche Glied genannt. Die Quellen der Gewichte stehen in `sources` |
| Wer schrieb und las Definitionen und Aussagen? | Stimmt, fehlte | ergänzt: von KI geschrieben, von keinem Mathematiker gelesen |
| Prüft Lean ohne `sorry` und ohne zusätzliche Axiome? | Ja, nur die drei üblichen Axiome | steht in den Metadaten unter `status` (`sorry_count: 0`, `axioms: []`), nicht im Abstract |
| „we know proofs only“ | Stimmt | „we know of proofs only“ |
| „oscillate forever“ schließt andere Verläufe aus | Stimmt | Frage umformuliert |
| Leeres Netz ausschließen | Der Satz gilt auch dort, trivial (Kommentar bei `threshold`) | nicht übernommen |
| Luo u. a. könnte auch die Stufensätze vorwegnehmen | Dafür haben wir keinen Beleg. „Novelty is unknown“ gilt für alles | nicht übernommen |
| „subpopulations“ statt „cities“, längerer Titel, Wortwahl | Geschmack | „cities“ und Titel bleiben, „nobody moves“ ist ergänzt |
