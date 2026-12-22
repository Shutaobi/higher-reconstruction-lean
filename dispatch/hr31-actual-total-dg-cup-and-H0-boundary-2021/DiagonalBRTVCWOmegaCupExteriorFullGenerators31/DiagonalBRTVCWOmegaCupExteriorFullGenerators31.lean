import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorStageSum31
import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalFullGenerators31
import HigherReconstruction.DiagonalBRTVCWOmegaFullDifferentialParts31
import HigherReconstruction.DiagonalBRTVCWOmegaCupColimitFull31

/-! Exterior Leibniz on every pair of original canonical direct-limit
representatives. All the inclusions are the actual `j`, including
their literal additive degree rebase. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularStage (Carrier)
open BoundedSingularHom (Limit j)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupFull_exterior_leibniz_jj31 (r s : ℤ) (t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) :
    omegaExteriorFull31 k A C (r+s)
      (boundedCupFull31 k r s (j k A B r t a) (j k B C s uₒ b)) =
    omegaFullDegree31 k A C (cupInternalRightDegree31 r s)
      (boundedCupFull31 k r (s+1) (j k A B r t a) (omegaExteriorFull31 k B C s (j k B C s uₒ b))) +
    exteriorSign k s • omegaFullDegree31 k A C (cupInternalLeftDegree31 r s)
      (boundedCupFull31 k (r+1) s (omegaExteriorFull31 k A B r (j k A B r t a)) (j k B C s uₒ b)) := by
  simp only [boundedCupFull_j_j31,omegaExteriorFull_j31,omegaFullDegree_j31]
  rw [← map_smul,← map_add]
  exact congrArg (j k A C ((r+s)+1) (t+uₒ))
    (boundedCupStage_exterior_leibniz31 k r s t uₒ a b)

#print axioms boundedCupFull_exterior_leibniz_jj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
