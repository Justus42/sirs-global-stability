# Nachprüfung zu Pull Request 339: die „Zwei einfachen Folgerungen“

26.12.2026, Prüfer: Claude Opus 5.6 (KI), nicht der Verfasser. Stand `fd73685`, `verallgemeinerung/schutzverlauf-klasse/SATZ.md`, Abschnitt 11, nur dieser Absatz und die Definitionen darüber. Gripenbergs Aufsatz habe ich nicht gelesen, (9) ist so genommen, wie es dort steht.

**Urteil: Die Formel und beide Folgerungen stimmen, auch für m = ∞.** Im Text fehlt nur die Begründung, dass h(∞) existiert (leicht, ein Satz).

- **Formel.** Für Re z > 0 ist |â| < 1, h wächst höchstens linear, also ĥ(1 − â) = Â − (1 − â)/z. Aus A(0) = 1 folgt h(0) = 0. Damit ist die Transformierte von dh gleich zĥ = zÂ/(1 − â) − 1. ✓ Für var(h) < ∞ und T < ∞ gilt sie auch auf der imaginären Achse außer bei 0, denn a hat eine Dichte, also ist â(iω) ≠ 1.
- **Erste Folgerung.** Folgt. F\* > 0 und z ≠ 0 genügen, z = 0 ist wegen 1 + F\*T > 1 keine Nullstelle.
- **h(∞) existiert immer, wenn T < ∞.** Mit dem Erneuerungsmaß U = Σ_{n≥0} a^{∗n} ist (∫_t^∞ a) ∗ U = 1, also h = A ∗ U − 1. A steigt nie und ist integrierbar, a hat eine Dichte. Der Erneuerungssatz gibt h(t) → T/m − 1, für m = ∞ mit T/m = 0. Den Fall „kein Grenzwert“ gibt es hier also nicht.
- **Es geht auch ohne diesen Satz.** Ist var(h) = ∞, ist nichts zu zeigen. Sonst existiert h(∞), und für reelles z → 0 geht Â → T und (1 − â)/z → m ∈ (0, ∞] (monotone Konvergenz).
- **Zweite Folgerung.** var(h) ≥ |h(∞) − h(0)| = |T/m − 1|. Also erzwingt (9) 0 < T/m < 2, das heißt m < ∞ **und** T < 2m. Für m = ∞ ist var(h) ≥ 1, und (9) scheitert immer. Das sollte dabeistehen, denn „T < 2m“ allein wäre dort erfüllt.
- **a gleichverteilt auf [0, ε].** m = ε/2, (9) scheitert also für jedes ε ≤ T. Zulässig ist dieses a, sobald P(ε) > 0, das gilt für kleines ε wegen A(0) = 1 und Rechtsstetigkeit. ✓

Gleitkommaprobe (fester Schutz T = 1, ε = 0,2, 0,8 und 1,5): h(∞) = 2/ε − 1 und die Formel bei z = 0,7 passen bis auf den Rasterfehler.
