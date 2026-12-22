import HigherReconstruction.DiagonalComparisonClasses
import HigherReconstruction.DiagonalEndProduct

/-!
# §2: the computed degreewise isomorphism respects composition

The source uses the original S-linear operators on Δ. The target uses
ordinary composition on endomorphisms of the K-injective J modelling
ΦΔ. No product is defined by transporting the source operation. The
underlying map, including its orientation, is fixed by the comparison
square with the resolution unit in every integer degree.

This is still relative to the two named derived-category inputs. It
does not identify ΦΔ with the Hochschild bimodule B or compare dg base
rings by itself.
-/

namespace HigherReconstruction.DiagonalComparison
noncomputable section
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal
open DiagonalEnd DiagonalCurved DiagonalRight DiagonalResidue DiagonalMixed
open DiagonalDualProbe DiagonalEnriched DiagonalTower DiagonalHom
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [CharZero k]
    {F : MvPowerSeries I (Periodic k)} {b : I → MvPowerSeries I (Periodic k)}
    (hb : Splits F b)
open DiagonalClasses
variable (R : Resolution (evaluated hb)) {n m : ℤ}
    (q : Quasi (rho hb R))

include q in
theorem classes_mul_cycles (x : cycles (endComplex F) n) (y : cycles (endComplex F) m) :
    classes hb R q (n+m) (cls (endComplex F) (n+m) (endCycle x y)) =
      mult (classes hb R q n (cls (endComplex F) n x))
           (classes hb R q m (cls (endComplex F) m y)) := by
  obtain ⟨z,hz⟩ := representative hb R x
  obtain ⟨w,hw⟩ := representative hb R y
  rw [classes_eval hb R q x z hz,classes_eval hb R q y w hw,mult_cls]
  apply classes_eval hb R q
  change Represents R ((strict hb).app (n+m) (compose x.val y.val)) (times rfl z.val w.val)
  rw [strict_mul]
  exact lift_times R rfl hz hw

include q in
theorem classes_mul (x : H (endComplex F) n) (y : H (endComplex F) m) :
    classes hb R q (n+m) (endMult x y) =
      mult (classes hb R q n x) (classes hb R q m y) := by
  obtain ⟨a,rfl⟩ := (exacts (endComplex F) n).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (exacts (endComplex F) m).mkQ_surjective y
  rw [endMult_cls]
  exact classes_mul_cycles hb R q a b

structure Multiplicative where
  equiv : ∀ n, H (endComplex F) n ≃ₗ[Coeff k I] H (target hb R) n
  realizes : ∀ n x, onH (out R) n (equiv n x) = onH (rho hb R) n x
  unit : equiv 0 (identityClass F) = idClass R.J
  mul : ∀ {n m : ℤ} (x : H (endComplex F) n) (y : H (endComplex F) m),
    equiv (n+m) (endMult x y) = mult (equiv n x) (equiv m y)

def multiplicative [DecidableEq I] (h : Nonlinear F)
    (extY : ThickYoneda (point hb)) (extH : RHomHocolim (L hb)) : Multiplicative hb R where
  equiv := classes hb R (rho_quasi hb R h extY extH)
  realizes n x := (iso (out R) (out_quasi R) n).apply_symm_apply (onH (rho hb R) n x)
  unit := classes_unit hb R _
  mul := classes_mul hb R _

#print axioms classes_mul_cycles
#print axioms classes_mul
#print axioms multiplicative
#check multiplicative
end
end HigherReconstruction.DiagonalComparison
