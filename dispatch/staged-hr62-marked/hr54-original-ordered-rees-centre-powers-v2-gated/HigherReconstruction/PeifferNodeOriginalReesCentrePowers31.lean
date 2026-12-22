import HigherReconstruction.PeifferNodeOriginalReesCentreBaseChange31
import Mathlib.RingTheory.Ideal.Maps

/-! Coefficient ideals of the original ordered Rees centre extend degree by
degree along the same completion map. This is a statement about ideals, not
about identification of graded localizations or their scheme. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

variable (k : Type u) [Field k]

theorem literalOriginalReesCentrePowBaseChange31 (n : ℕ) :
    (literalOriginalReesCentre31 k ^ n).map
        (baseEval (reflection k) (formalS k)).toRingHom =
      (reflection k).I ^ n :=
  (Ideal.map_pow (baseEval (reflection k) (formalS k)).toRingHom
    (literalOriginalReesCentre31 k) n).trans
    (congrArg (fun J : Ideal (reflection k).base => J ^ n)
      (literalOriginalReesCentreBaseChange31 k))

#print axioms literalOriginalReesCentrePowBaseChange31
end HigherReconstruction.ResidueDual.Node.Cech
end
