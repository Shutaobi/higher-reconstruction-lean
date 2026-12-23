import HigherReconstruction.PeifferStableBase
import HigherReconstruction.PaperJoins.Sec051OriginalMCMCechCentralizerTransport

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open FiniteQuotient FiniteQuotient.Standard CechSupport
attribute [local instance] cechKModule51
universe u
variable (k : Type u) [Field k] {R M : Type u} [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

/-- Same geometric denominator on both sides. The R-algebra comparison is
exactly the k-algebra mark on its underlying ring, not a new choice. -/
def originalStableToH0Cech51 (t : R) :
    Loc.H t (Stable R M) ≃ₗ[k] Loc.H t ((Standard.C R M).A k) := by
  let b := Standard.actualBase (T:=R) (M:=M) k
  have kill (x : Stable R M) (hx : b.toLinearMap x = 0) : ∃ n : ℕ, t^n • x = 0 := by
    have h : x = 0 := b.injective (hx.trans b.map_zero.symm)
    exact ⟨0,by rw [h,smul_zero]⟩
  let e := Loc.OriginalReductionPC.equivH t b.toLinearMap b.surjective kill
  exact { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
          map_add' := e.map_add, map_smul' := fun c x => e.map_smul (algebraMap k R c) x }

theorem originalStableToH0Cech_layer51 (t : R) (n : ℕ) (x : Stable R M) :
    (originalStableToH0Cech51 (R:=R) (M:=M) k t).toLinearMap (Loc.layer t (Stable R M) n x) =
      Loc.layer t ((Standard.C R M).A k) n (Standard.actual (T:=R) (M:=M) k x) :=
  Loc.OriginalReductionPC.mapH_layer t
    (Standard.actualBase (T:=R) (M:=M) k).toLinearMap n x

/-- Full algebraic k-dual by inverse precomposition, on the same denominator. -/
def originalStableToH0Dual51 (t : R) :
    originalCechOmega51 k R (Stable R M) t ≃ₗ[k]
      originalCechOmega51 k R ((Standard.C R M).A k) t :=
  (originalStableToH0Cech51 (R:=R) (M:=M) k t).arrowCongr (LinearEquiv.refl k k)

theorem originalStableToH0Dual_layer51 (t : R)
    (w : originalCechOmega51 k R (Stable R M) t) (n : ℕ) (y : (Standard.C R M).A k) :
    ((originalStableToH0Dual51 (R:=R) (M:=M) k t).toLinearMap w)
      (Loc.layer t ((Standard.C R M).A k) n y) =
      w (Loc.layer t (Stable R M) n ((Standard.actual (T:=R) (M:=M) k).symm y)) := by
  let A := Standard.actual (T:=R) (M:=M) k
  let e := originalStableToH0Cech51 (R:=R) (M:=M) k t
  let v := Loc.layer t ((Standard.C R M).A k) n y
  have h : e.toLinearMap (Loc.layer t (Stable R M) n (A.symm y)) = v :=
    (originalStableToH0Cech_layer51 (R:=R) (M:=M) k t n (A.symm y)).trans
      (congrArg (Loc.layer t ((Standard.C R M).A k) n) (A.apply_symm_apply y))
  change w (e.symm v) = w (Loc.layer t (Stable R M) n (A.symm y))
  exact congrArg w (e.injective ((e.apply_symm_apply v).trans h.symm))

#print axioms originalStableToH0Cech_layer51
#print axioms originalStableToH0Dual_layer51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
