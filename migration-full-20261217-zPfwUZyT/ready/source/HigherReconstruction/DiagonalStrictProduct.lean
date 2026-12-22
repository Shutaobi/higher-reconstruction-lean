import HigherReconstruction.DiagonalComparisonTheorem
import HigherReconstruction.DiagonalEnrichedLeibniz

/-!
# Application of Φ is strictly unital and multiplicative before resolution

The resolved comparison is the same map followed by the unit, not a
choice of a linear isomorphism on cohomology groups.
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

def strict : Chain (endComplex F) (maps (evaluated hb) (evaluated hb)) :=
  (yoneda (point hb) (deltaProbe F) (deltaR F) (Natural.id (evaluated hb))).comp (asEnd F)

def identity (F : MvPowerSeries I (Periodic k)) : (endComplex F).X 0 :=
  ⟨LinearMap.id,(delta_degree_iff F 0 LinearMap.id).mp (by
    intro m x hx
    rwa [add_zero])⟩

theorem identity_closed : (endComplex F).d 0 (identity F) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  have h := inc_d F 0 (identity F) z
  exact h.trans (sub_self _)

theorem strict_one : (strict hb).app 0 (identity F) = one (evaluated hb) := by
  apply graded_ext
  intro X q t e g
  obtain ⟨rfl⟩ : q=t := by omega
  rfl

variable {n m : ℤ}

omit [CharZero k] in
theorem compose_closed (x : (endComplex F).X n) (y : (endComplex F).X m)
    (hx : (endComplex F).d n x = 0) (hy : (endComplex F).d m y = 0) :
    (endComplex F).d (n+m) (compose x y) = 0 := by
  change differential F n _ = 0 at hx
  change differential F m _ = 0 at hy
  apply Subtype.ext
  rw [show ((endComplex F).d (n+m) (compose x y)).val = _ from compose_delta F x y,hx,hy]
  change 0 * y.val + CompletedDiagonalOperators.parity x.val * 0 = 0
  rw [zero_mul,mul_zero,add_zero]

theorem strict_mul (x : (endComplex F).X n) (y : (endComplex F).X m) :
    (strict hb).app (n+m) (compose x y) =
      times rfl ((strict hb).app n x) ((strict hb).app m y) := by
  apply graded_ext
  intro X q t e g
  rfl

theorem rho_via_strict (R : Resolution (evaluated hb)) (x : (endComplex F).X n) :
    (rho hb R).app n x =
      times (zero_add n) (closedMap R.unit) ((strict hb).app n x) := by
  apply graded_ext
  intro X q t e g
  rw [times_at _ _ _ _ _ e]
  rfl

#print axioms strict_one
#print axioms identity_closed
#print axioms compose_closed
#print axioms strict_mul
#print axioms rho_via_strict
end
end HigherReconstruction.DiagonalComparison
