# Netzsatz mit Todesfällen, die drei offenen Fälle: was nicht ging

24.12.2026, Claude Opus 5.6 (KI). Was ging, steht in `verallgemeinerung/todesfaelle-netz-luecken/SATZ.md` (Bezeichnungen von dort). Offen bleibt η = 0, γ > 0, (I₁) und (I₂) verletzt, 0 < ν < ν*, mit Todesfällen. Vorher schon: `todesfaelle-schnelle-genesung-impfung.md`.

**Beweisversuche für die Lücke**

- **Zwei Paare wie in Fall II von [D]:** Das Gewicht c₂ ist wegen l₂ < ê negativ. Ein Paar mit negativem Gewicht liefert die falsche Richtung.
- **Ein Paar plus Impfteil (Abschnitt 5 dort):** Für ν < ν* ist das Gewicht des langsamsten Filters negativ, und [D]-Lemma 1 gilt für ihn nicht.
- **Funktion aus Fall I von [D]:** Mit Impfung bleibt das Glied −εΘνℓs übrig. Der Versuch, P ≡ 0 für e < 1 zu setzen, ist nicht zu Ende geführt.
- **j = j₀ + j₁ aufspalten** (ohne Impfung und Impfteil): h(j/e) ist nicht linear, und j₀ kann negativ werden.
- **X = x + z₂ als neue Größe (Empfängliche und geimpfte Immune zusammen):** Als Reserve bleibt νℓ(u − s)²/(su), u der gleitende Wert der geimpften Immunen. Ob sie reicht, ist nicht geklärt, der Ansatz ist nicht zu Ende geführt.

Kein Hinweis auf ein Gegenbeispiel: Eine gezielte Suche in einer Stadt fand keinen Verstoß, auch nicht ohne das Glied h(j/e). Vermutlich gilt der Satz dort also.

**Zum Gegenbeispiel (Immune sterben häufiger als Kranke)**

- **200 Paare mit m und c aus dem Grenzmodell:** Die Welle verschwindet beim Verfolgen schon bei a = β ≈ 1,7·10⁻⁴ (Umkehrpunkt). Mit 300 Paaren und angepasstem c geht es bis etwa 0,004 bis 0,008.
- **Noch mildere Raten (K = 10³, D = 3·10⁵):** Newton kommt nahe einem Umkehrpunkt nicht weiter. Ob es mildere Beispiele mit mehr Städten gibt, ist offen.
- **Direkt vom Grenzmodell ins volle Modell** springen oder mit Gauß-Kollokation rechnen: Newton divergiert. Radau IIA und der Umweg über das langsame Modell gehen.

**Fehlalarme der Suche:** Ein Lauf mit einer Schranke für (μ + f₁)/(μ + l₁) meldete Verstöße bei Schranke 8 und 30. Der Grund war Auslöschung bei der Berechnung von l₁, das wahre Verhältnis lag über 10⁵. Mit genauer Berechnung verschwanden sie.
