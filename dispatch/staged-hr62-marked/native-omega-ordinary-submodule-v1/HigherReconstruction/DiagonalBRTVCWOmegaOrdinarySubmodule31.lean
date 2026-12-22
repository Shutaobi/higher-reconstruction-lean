import HigherReconstruction.DiagonalBRTVCWOmegaArityZeroEquivariance31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularExterior

/-! Arity zero and actual R-linearity on an Ω-stage. In the full carrier,
an arity-zero family is killed by the actual exterior differential
exactly when every one of its ordinary entries is R-linear for the
twisted target action. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaOrdinaryIngress31
open BoundedSingularStage (Carrier idx)
open BoundedSingularExterior (exteriorCast exterior_index exteriorStage exteriorLinear)
open OmegaArityZero31 (coface_zero_iff_acts31)
open BoundedExterior (exteriorSign)
open GenericTensorDescend (coface)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

def supportZero31 (A B : BoundedCoh R) (q : ℤ) (t : ℕ) : Submodule k (Carrier k A B t q) where
  carrier := {a | ∀ (p : ℕ) (i : ℤ), a (p+1) i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by intro x y hx hy p i; simp only [Pi.add_apply, hx p i, hy p i, zero_add]
  smul_mem' := by intro c x hx p i; simp only [Pi.smul_apply, hx p i, smul_zero]

def ordinarySub31 (A B : BoundedCoh R) (q : ℤ) (t : ℕ) : Submodule k (Carrier k A B t q) :=
  supportZero31 k A B q t ⊓ LinearMap.ker (exteriorLinear k (A:=A) (B:=B) q t)

private theorem stageCast_inj31 (B : BoundedCoh R) (t : ℕ) {i j : ℤ} (e : i = j) :
    Function.Injective (atStage k (M:=B.term i) (N:=B.term j) t (BoundedCoh.castComponent B e)) := by
  cases e
  change Function.Injective (atStage k (M:=B.term i) (N:=B.term i) t LinearMap.id)
  rw [atStage_id]
  exact Function.injective_id

private theorem exteriorCast_inj31 (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ) :
    Function.Injective (exteriorCast k B q p t i) :=
  stageCast_inj31 k B t (exterior_index q p t i)

private theorem exterior_scalar_cancel31 {V : Type u} [AddCommGroup V] [Module k V]
    (q : ℤ) (x : V) (h : exteriorSign k q • x = 0) : x = 0 := by
  by_cases he : q % 2 = 0
  · simpa only [exteriorSign, if_pos he, one_smul] using h
  · simpa only [exteriorSign, if_neg he, neg_smul, one_smul, neg_eq_zero] using h

theorem mem_ordinarySub31 (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    a ∈ ordinarySub31 k A B q t ↔
      (∀ (p : ℕ) (i : ℤ), a (p+1) i = 0) ∧
      ∀ (i : ℤ) (r : R) (x : stage k (A.term i) 0),
        a 0 i (action k (A.term i) r x) =
          StalkStages.acts k (B.term (idx q 0 t i)) t r (a 0 i x) := by
  change (∀ (p : ℕ) (i : ℤ), a (p+1) i = 0) ∧
    exteriorStage k q t a = 0 ↔ _
  constructor
  · rintro ⟨hs,he⟩
    refine ⟨hs, fun i => (coface_zero_iff_acts31 k t (a 0 i)).1 ?_⟩
    have h : exteriorSign k q • (exteriorCast k B q 0 t i).comp
        (coface k R (A.term i) 0 t (a 0 i)) = 0 := congrFun (congrFun he 1) i
    have h0 := exterior_scalar_cancel31 k q _ h
    apply LinearMap.ext
    intro x
    apply exteriorCast_inj31 k B q 0 t i
    exact (LinearMap.congr_fun h0 x).trans ((exteriorCast k B q 0 t i).map_zero).symm
  · rintro ⟨hs,hr⟩
    refine ⟨hs, ?_⟩
    funext p i
    cases p with
    | zero => rfl
    | succ p =>
      cases p with
      | zero =>
        have h0 := (coface_zero_iff_acts31 k t (a 0 i)).2 (hr i)
        rw [exteriorStage, h0, LinearMap.comp_zero, smul_zero]
      | succ p => rw [exteriorStage, hs p i, map_zero, LinearMap.comp_zero, smul_zero]

#print axioms ordinarySub31
#print axioms mem_ordinarySub31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaOrdinaryIngress31
end
