# Zweites Gegenlesen des Abstracts durch Gemini 4 Neon

Zusammenfassung von Claude Opus 5.6, der Sitzung, die die Palomar-Texte geschrieben hat. Den vollen Wortlaut hat Justus am 23.12.2026 im Projektchat übergeben, er liegt nicht im Repo.

- **Wer:** Gemini 4 Neon (Google, Einstellung high), 23.12.2026, Version nach Angabe von Justus.
- **Gelesen:** nur Titel und Abstract, in einem Entwurf vom 23.12.2026. Kein Lean, keine Beweise. Das danach geänderte Abstract hat es nicht gelesen.
- **Gesamturteil dort:** klar und ehrlich, mit Punkten zum Abgleich gegen Lean und Vorschlägen zur Lesbarkeit. Die Neuheit hänge an der ungeklärten Literatur, vor allem Luo u. a. 2021.

„Stimmt“ heißt: an `lean/Challenge.lean` nachgesehen.

| Befund | Nachgeprüft | Folge |
|---|---|---|
| Stadienmodelle: Welche Next-Generation-Matrix ist irreduzibel? | Berechtigte Frage. In Lean hat sie eine Zeile und Spalte **je Stadt**, nicht je Stadium (`Stages.Params.nextGen`, `TwoStage.Params.nextGen`). Die alte Fassung sagte das nicht | ergänzt |
| „normal size“ ungenau | Stimmt. Die Einheit ist die Größe im Gleichgewicht ohne Infektion und ohne Impfung | in allen englischen Texten ergänzt |
| Endlich viele Städte | Stimmt (`Fin n`) | ergänzt |
| Städte mit und ohne Geburten im selben Netz | Erlaubt, die Bedingung gilt je Stadt | jetzt ausdrücklich |
| t_i neben der Zeit t | Stimmt, nur Bezeichnung | heißt im Abstract a_i, „with a suitable constant“ |
| Ist V wirklich strikt? | **Ja.** `StrictLyapunov` verlangt zu jeder Zeit t > 0 eine negative Ableitung, solange der Verlauf nicht im Gleichgewicht ist. LaSalle wird dafür nicht gebraucht | „strict“ bleibt |
| μ_i = 0 in (1) und (2) erlaubt? | Ja (`μ_nonneg`), in (3) kommt μ nicht vor | ergänzt, eine gemeinsame Rate μ_i ≥ 0 je Stadt |
| Übergänge nur innerhalb einer Stadt | Stimmt (`T i p q`) | ergänzt |
| g(y)/y nur für y > 0 | Stimmt (`ratio_decreasing` auf `Ioi 0`) | berichtigt |
| Lipschitz folgt aus den Bedingungen | Stimmt | als Folge genannt |
| „nobody moves“ missverständlich | Stimmt, Pendeln kann in W stecken | „without migration between the cities“ |
| Bedingungen in Worten und Formeln gemischt | Stimmt | in Formeln: muS_i <= 2 min(muI_i, muR_i) |
| Beweis des Satzes mit beliebigen Sterberaten fehlt in der Skizze | Stimmt | ein Satz ergänzt |
| „For several“ | Stimmt | „For several populations“ |
| Ohne `sorry`, nur Standardaxiome? | Ja, vom Vergleichsprogramm geprüft | jetzt auch im Abstract |
| Gleichungen auf eigene Zeilen | Stimmt | umgesetzt |
| R0 besser als R_c oder R_v | Nur Bezeichnung | **nicht übernommen.** R0 heißt so auch in Lean, und „takes vaccination into account“ steht dabei |
| LaTeX statt Text | Ob die Registry Formeln setzt, ist nicht geprüft | **nicht übernommen**, reiner Text ist überall lesbar |
| Auf arXiv-Länge kürzen, Literaturverweise weglassen | Die Registry erlaubt 10.000 Zeichen | **nicht übernommen.** Volle Angaben stehen unter `sources` |
| Luo u. a. 2021 ist ein SEIRS-Modell mit Diffusion | **Von uns nicht prüfbar**, deckt sich mit der Angabe von ChatGPT (Dot) | im Abstract „related multi-group model with diffusion“, der Vorbehalt bleibt |
