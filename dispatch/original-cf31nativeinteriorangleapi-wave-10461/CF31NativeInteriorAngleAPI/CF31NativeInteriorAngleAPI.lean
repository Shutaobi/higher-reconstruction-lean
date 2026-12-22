import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
#check Real.arccos_eq_arctan
#check Real.arctan_eq_arccos
#check Real.cos_sub
#check Real.sin_sub
theorem cf31NativeDiffAtArctan : ContDiff ℝ ⊤ Real.arctan := Real.contDiff_arctan
#print axioms cf31NativeDiffAtArctan
