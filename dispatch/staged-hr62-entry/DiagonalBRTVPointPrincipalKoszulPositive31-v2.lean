import HigherReconstruction.DiagonalBRTVPointAmbientKoszulGradedExact31
import HigherReconstruction.DiagonalBRTVPrincipalQuotientComplex31

/-! Reduce the actual pure ambient Koszul differential modulo F, and
use the elementwise lifting proof on all exterior degrees at least two.
The exceptional degree one is intentionally excluded. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian ExteriorFiniteBasis DiagonalExterior
open DiagonalTower KoszulQuotientCycleLift31
universe u
variable (k I : Type u) [Field k] [Fintype I]
variable (F : P k I)

theorem pointKoszulSlab31_F_injective (n : ℤ) (hF : F ≠ 0) :
    Function.Injective (fun x : pointKoszulSlab31 k I n => F • x) := by
  intro x y h
  apply Subtype.ext
  apply (exteriorPiBasis (P k I) I).repr.injective
  apply Finsupp.ext
  intro i
  have he := congrArg (fun z : pointKoszulSlab31 k I n => (exteriorPiBasis (P k I) I).repr z.val i) h
  change (exteriorPiBasis (P k I) I).repr (F • x.val) i =
    (exteriorPiBasis (P k I) I).repr (F • y.val) i at he
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at he
  exact mul_left_cancel₀ hF he

abbrev pointPrincipalKoszul31 :=
  principalQuotCochain31 (pointAmbientKoszul31 k I) F

theorem pointPrincipalKoszul31_exact_exterior_ge_two (n : ℤ)
    (hn : n+1 ≤ -2) (hF : F ≠ 0)
    (x : (pointPrincipalKoszul31 k I F).X (n+1))
    (hx : (pointPrincipalKoszul31 k I F).d (n+1) x = 0) :
    ∃ y : (pointPrincipalKoszul31 k I F).X n, (pointPrincipalKoszul31 k I F).d n y = x :=
  positive_exact (principalQuotReduction31 (pointAmbientKoszul31 k I) F) n
    (pointKoszulSlab31_F_injective k I F (n+1+1+1) hF)
    (pointAmbientKoszul31_exact_away_zero k I n (by omega))
    (pointAmbientKoszul31_exact_away_zero k I (n+1) (by omega)) x hx

#print axioms pointKoszulSlab31_F_injective
#print axioms pointPrincipalKoszul31_exact_exterior_ge_two
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
