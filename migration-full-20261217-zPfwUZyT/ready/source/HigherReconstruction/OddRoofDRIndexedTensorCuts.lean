import HigherReconstruction.OddRoofDRIndexedCutSeed
import Mathlib.Data.Finset.NatAntidiagonal

/-! Assemble a concrete family of binary cuts on a direct sum, and
read each output length bidegree exactly. No coassociativity premise. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
open Finset
open scoped TensorProduct DirectSum BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 95000

variable {k : Type} [CommSemiring k] (G : ℕ → Type) [∀ m, AddCommMonoid (G m)] [∀ m, Module k (G m)]
local notation "V" => Carrier G
local notation "V₂" => BiCarrier (k:=k) G
local notation "K₂" => BiPiece (k:=k) G

def inputCut (C : ∀ l r : ℕ, G (l+r) →ₗ[k] (G l ⊗[k] G r))
    (n l r : ℕ) : G n →ₗ[k] (G l ⊗[k] G r) :=
  inputCutSeed k G C n l r

variable (C : ∀ l r : ℕ, G (l+r) →ₗ[k] (G l ⊗[k] G r))

theorem inputCut_exact (l r : ℕ) (x : G (l+r)) :
    (inputCut (k:=k) G C (l+r) l r) x = (C l r) x :=
  LinearMap.congr_fun (inputCutSeed_same k G C l r) x

theorem inputCut_other {n l r : ℕ} (h : n ≠ l+r) (x : G n) :
    (inputCut (k:=k) G C n l r) x = 0 :=
  (LinearMap.congr_fun (inputCutSeed_other k G C h) x).trans rfl

private abbrev LengthCuts (n : ℕ) := ↥(Finset.antidiagonal n)

def cutByLength (n : ℕ) : G n →ₗ[k] V₂ :=
  ∑ t : LengthCuts n, (DirectSum.lof k (ℕ × ℕ) K₂ t.val).comp (inputCut (k:=k) G C n t.val.1 t.val.2)

theorem cutByLength_read (n l r : ℕ) (x : G n) :
    DirectSum.component k (ℕ × ℕ) K₂ (l,r) (cutByLength (k:=k) G C n x) = inputCut (k:=k) G C n l r x := by
  simp only [cutByLength,LinearMap.sum_apply,LinearMap.comp_apply,map_sum]
  by_cases h : n=l+r
  · let t : LengthCuts n := ⟨(l,r),Finset.mem_antidiagonal.mpr h.symm⟩
    rw [sum_eq_single t]
    · exact DirectSum.component.lof_self k _ _
    · intro j _ hne
      have e : j.val ≠ (l,r) := fun e => hne (Subtype.ext e)
      rw [DirectSum.component.of,dif_neg e]
    · simp
  · rw [inputCut_other (k:=k) G C h]
    apply sum_eq_zero
    intro j _
    have e : j.val ≠ (l,r) := by
      intro e
      have hj := Finset.mem_antidiagonal.mp j.property
      rw [e] at hj
      exact h hj.symm
    rw [DirectSum.component.of,dif_neg e]

def cutDirect : V →ₗ[k] V₂ := DirectSum.toModule k ℕ V₂ (cutByLength (k:=k) G C)

def deconcat : V →ₗ[k] V ⊗[k] V :=
  (pairEquiv (k:=k) G).symm.toLinearMap.comp (cutDirect (k:=k) G C)

theorem deconcat_on_length (n l r : ℕ) (x : G n) :
    pairProjection (k:=k) G l r (deconcat (k:=k) G C (DirectSum.lof k ℕ G n x)) = inputCut (k:=k) G C n l r x := by
  let y := cutDirect (k:=k) G C (DirectSum.lof k ℕ G n x)
  have e := LinearMap.congr_fun (pair_projection_read (k:=k) G l r) ((pairEquiv (k:=k) G).symm y)
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] at e
  change pairProjection (k:=k) G l r ((pairEquiv (k:=k) G).symm y) = _
  rw [← e]
  change DirectSum.component k (ℕ × ℕ) K₂ (l,r) (cutDirect (k:=k) G C (DirectSum.lof k ℕ G n x)) = _
  rw [cutDirect,DirectSum.toModule_lof]
  exact cutByLength_read (k:=k) G C n l r x

theorem projection_deconcat (l r : ℕ) :
    (pairProjection (k:=k) G l r).comp (deconcat (k:=k) G C) = (C l r).comp (projection (k:=k) G (l+r)) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  change pairProjection (k:=k) G l r (deconcat (k:=k) G C (DirectSum.lof k ℕ G n x)) =
    (C l r) (projection (k:=k) G (l+r) (DirectSum.lof k ℕ G n x))
  rw [deconcat_on_length]
  unfold projection
  by_cases h : n=l+r
  · subst n
    rw [inputCut_exact,DirectSum.component.lof_self]
  · rw [inputCut_other (k:=k) G C h,DirectSum.component.of,dif_neg h,map_zero]

#print axioms cutByLength_read
#print axioms deconcat_on_length
#print axioms projection_deconcat
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor

