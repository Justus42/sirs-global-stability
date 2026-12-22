# Netze unter der schärfsten Bedingung (C): Funktionen, die nicht gehen

22.12.2026, Claude Opus 5.6. Offene Frage aus `verallgemeinerung/saettigung/SATZ.md`, Abschnitt 5, Bezeichnungen von dort: Reicht in Netzen, dass g steigt und (1 − y)g(y)/y fällt?
Nach drei Anläufen abgebrochen. Die Suchprogramme zu 1 und 3 sind nicht abgelegt, diese Suchen sind also nicht nachprüfbar.

**Was man bräuchte.** Unter (C) liegt g(y)/g(y*) zwischen 1 und π = [y/(1 − y)]/[y*/(1 − y*)] statt zwischen 1 und v = y/y*. Es genügt also je Stadt eine Funktion S(x, y, z) mit S' ≤ J*[h(φ) − h(π)] für jeden Druck φ.
Im Grenzfall ohne Immunität (z* → 0, SIS) ist S = G(1 − y) + G(y) dafür die einzige Möglichkeit.

1. **G(x) + G(y) + eine beliebige Funktion von z.** Geht nicht: Für kleines z* und u → 0 verlangen verschiedene Zustände mit demselben z unvereinbare Steigungen. Gefunden bei der Suche über 4.000 zufällige Gleichgewichte.
2. **G(1 − y) + G(y) + eine Funktion von u/s.** Geht nicht (Handrechnung): Für u > s braucht der Zusatz bei v → 0 positive und bei v → ∞ negative Steigung.
3. **Freie Funktionen von x, von 1 − y, von z und von u/s zusammen** (lineare Optimierung, μ = 0, wenige Gleichgewichte). Mit allen vier wurde kein Widerspruch gefunden, die Optimierung war aber nicht fertig, ein paar Zustände blieben verletzt.
   Lässt man die Funktion von x, die von 1 − y oder die von u/s weg, meldete sie einen Widerspruch (geprüft nur an x*, y*, z* = 0,4; 0,5; 0,1). Ohne die Funktion von z blieb es unentschieden. Eine Formel ist nicht abzulesen.

**Was dafür spricht, dass die Aussage stimmt:** Eine Stadt ist bewiesen, kleine Störungen im Netz auch, 4.009 simulierte Netze liefen ein, und die erzwungene Stadt (`forced_city.py`) verstärkt in der passenden Größe nie.

**Nächste Idee, nicht versucht:** S als größten erreichbaren Überschuss über alle Druckverläufe numerisch berechnen und daran eine Formel ablesen, zuerst für z* → 0.
