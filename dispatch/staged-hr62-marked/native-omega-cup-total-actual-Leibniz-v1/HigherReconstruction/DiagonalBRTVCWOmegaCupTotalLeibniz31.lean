import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorFull31
import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalFull31

/-! The Leibniz equation for the original total differential on
both genuine Chen--Wang singular Hom direct limits. Composition
associativity and the marked comparison are separate. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularHom (Limit differential)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupFull_leibniz31 (r s : ℤ) (a : Limit k A B r) (b : Limit k B C s) :
    differential k A C (r+s) (boundedCupFull31 k r s a b) =
    omegaFullDegree31 k A C (cupInternalRightDegree31 r s)
      (boundedCupFull31 k r (s+1) a (differential k B C s b)) +
    exteriorSign k s • omegaFullDegree31 k A C (cupInternalLeftDegree31 r s)
      (boundedCupFull31 k (r+1) s (differential k A B r a) b) := by
  simp only [omegaFull_d_eq_parts31,LinearMap.add_apply,
    boundedCupFull_internal_leibniz31,boundedCupFull_exterior_leibniz31,map_add,smul_add]
  abel

#print axioms boundedCupFull_leibniz31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
