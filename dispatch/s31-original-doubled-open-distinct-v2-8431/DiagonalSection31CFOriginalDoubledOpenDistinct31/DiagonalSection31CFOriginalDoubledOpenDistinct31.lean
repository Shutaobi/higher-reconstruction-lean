import HigherReconstruction.DiagonalSection31CFOriginalDoubledOpenReads31

/-! A point and its reflected label lie on opposite sides of the real
line. This proves that the published doubling sends the original open
configuration to a configuration of pairwise distinct planar points. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

variable {b m : ℕ}

theorem cf31DoubleOpenPoint_injective (U : CFConfPlus31 ℝ b m) :
    Function.Injective (cf31DoubleOpenPoint U) := by
  have airReflect (i j : Fin (b+1)) : U.air i ≠ bar (U.air j) := by
    intro h
    have hh : (U.air i).2 = -(U.air j).2 := congrArg Prod.snd h
    exact (ne_of_gt (lt_trans (neg_neg_of_pos (U.positive j)) (U.positive i))) hh
  have airGround (i : Fin (b+1)) (j : Fin m) : U.air i ≠ (U.real j,0) := by
    intro h
    exact (ne_of_gt (U.positive i)) (congrArg Prod.snd h)
  have reflectGround (i : Fin (b+1)) (j : Fin m) : bar (U.air i) ≠ (U.real j,0) := by
    intro h
    have hh : -(U.air i).2 = 0 := congrArg Prod.snd h
    exact (ne_of_lt (neg_neg_of_pos (U.positive i))) hh
  have reflectInj (i j : Fin (b+1)) (h : bar (U.air i) = bar (U.air j)) : i = j := by
    have hx : (bar (U.air i)).1 = (bar (U.air j)).1 := congrArg Prod.fst h
    change (U.air i).1 = (U.air j).1 at hx
    have hy : -(U.air i).2 = -(U.air j).2 := congrArg Prod.snd h
    exact U.distinct (Prod.ext hx (neg_injective hy))
  intro p q h
  rcases p with i | (i | i) <;> rcases q with j | (j | j)
  · exact congrArg Sum.inl (U.distinct h)
  · exact (airReflect i j h).elim
  · exact (airGround i j h).elim
  · exact (airReflect j i h.symm).elim
  · exact congrArg (fun k : Fin (b+1) => (Sum.inr (Sum.inl k) : CFDoubleLabels31 b m))
      (reflectInj i j h)
  · exact (reflectGround i j h).elim
  · exact (airGround j i h.symm).elim
  · exact (reflectGround j i h.symm).elim
  · have hh : U.real i = U.real j := congrArg Prod.fst h
    exact congrArg (fun k : Fin m => (Sum.inr (Sum.inr k) : CFDoubleLabels31 b m))
      (U.ordered.injective hh)

#print axioms cf31DoubleOpenPoint_injective
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
