import PierceFalseStep

/-! Check the exact upstream hypothesis and audit the disproof and its core lemmas. -/

example : ¬ (_root_.OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1.H1) := _root_.OMA.disproof

#print axioms OMA.disproof
#print axioms PierceCounterexample.parabola_difference
#print axioms PierceCounterexample.no_separator
