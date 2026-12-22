import HigherReconstruction.D5GeoKoszulSocle
import HigherReconstruction.D5GeoKoszulRetract
import HigherReconstruction.D5GeoIWTorsion

/-!
Only the following special case of the IW 4.3 consequence is
derived here. We use a specified common regular sequence on M and
End(R ⊕ M), not a dimension count on either Ext or stable Hom.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u

variable {K S R M N : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1100000

namespace Frame
variable (U : Frame F M)
variable [IsLocalRing R] {p q r : R}

theorem fourThree_of_regular
    (inMax : ∀ a ∈ [r,q,p], a ∈ IsLocalRing.maximalIdeal R)
    (reg : Depth.Weak M [r,q,p])
    (endReg : Depth.Weak (Module.End R (R × M)) [r,q,p]) :
    U.FourThree := by
  rw [Depth.Weak] at reg
  exact Odd.Koszul.powers U.cover (inMax p (by simp)) (inMax q (by simp)) (inMax r (by simp))
    reg.1 (Odd.Koszul.end_reg _ endReg)

end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
