import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-! Faithful bidegree projections of a tensor of two direct sums.
The proof is generic in the fibers so no model-specific grade needs
to be unfolded during the tensor calculations. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
open Finset
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 90000

variable {k : Type} [CommSemiring k] (G : ℕ → Type) [∀ m, AddCommMonoid (G m)] [∀ m, Module k (G m)]
abbrev Carrier := ⨁ m : ℕ, G m
abbrev BiPiece (ij : ℕ × ℕ) := G ij.1 ⊗[k] G ij.2
abbrev BiCarrier := ⨁ ij : ℕ × ℕ, BiPiece (k:=k) G ij

local notation "V" => Carrier G
local notation "V₂" => BiCarrier (k:=k) G
local notation "K₂" => BiPiece (k:=k) G

def pairEquiv : V ⊗[k] V ≃ₗ[k] V₂ := TensorProduct.directSum k k G G

def projection (l : ℕ) : V →ₗ[k] G l := DirectSum.component k ℕ G l

def pairProjection (l r : ℕ) : V ⊗[k] V →ₗ[k] K₂ (l,r) :=
  TensorProduct.map (projection (k:=k) G l) (projection (k:=k) G r)

theorem pairEquiv_symm_at (i j : ℕ) (x : G i) (y : G j) :
    (pairEquiv (k:=k) G).symm (DirectSum.lof k (ℕ × ℕ) K₂ (i,j) (x ⊗ₜ[k] y)) =
      (DirectSum.lof k ℕ G i x ⊗ₜ[k] DirectSum.lof k ℕ G j y) :=
  TensorProduct.directSum_symm_lof_tmul k k i x j y

theorem pair_projection_read (l r : ℕ) :
    (DirectSum.component k (ℕ × ℕ) K₂ (l,r)).comp (pairEquiv (k:=k) G).toLinearMap =
      pairProjection (k:=k) G l r := by
  let E := pairEquiv (k:=k) G
  let π := DirectSum.component k (ℕ × ℕ) K₂ (l,r)
  have h : π = (pairProjection (k:=k) G l r).comp E.symm.toLinearMap := by
    apply DirectSum.linearMap_ext
    rintro ⟨i,j⟩
    apply TensorProduct.ext'
    intro x y
    change DirectSum.component k (ℕ × ℕ) K₂ (l,r)
        (DirectSum.lof k (ℕ × ℕ) K₂ (i,j) (x ⊗ₜ[k] y)) =
      pairProjection (k:=k) G l r
        ((pairEquiv (k:=k) G).symm (DirectSum.lof k (ℕ × ℕ) K₂ (i,j) (x ⊗ₜ[k] y)))
    rw [pairEquiv_symm_at,pairProjection,TensorProduct.map_tmul]
    unfold projection
    by_cases hi : i=l
    · subst i
      by_cases hj : j=r
      · subst j
        simp only [DirectSum.component.lof_self]
      · have hij : (l,j) ≠ (l,r) := fun e => hj (congrArg Prod.snd e)
        rw [DirectSum.component.of,dif_neg hij,DirectSum.component.lof_self,
          DirectSum.component.of,dif_neg hj,TensorProduct.tmul_zero]
    · have hij : (i,j) ≠ (l,r) := fun e => hi (congrArg Prod.fst e)
      rw [DirectSum.component.of,dif_neg hij,DirectSum.component.of,dif_neg hi,TensorProduct.zero_tmul]
  apply LinearMap.ext
  intro z
  have e := LinearMap.congr_fun h (E z)
  change π (E z) = pairProjection (k:=k) G l r (E.symm (E z)) at e
  rw [LinearEquiv.symm_apply_apply] at e
  exact e

theorem pairProjection_ext {x y : V ⊗[k] V}
    (h : ∀ l r, pairProjection (k:=k) G l r x = pairProjection (k:=k) G l r y) : x=y := by
  apply (pairEquiv (k:=k) G).injective
  apply DirectSum.ext_component k
  rintro ⟨l,r⟩
  exact (LinearMap.congr_fun (pair_projection_read (k:=k) G l r) x).trans
    ((h l r).trans (LinearMap.congr_fun (pair_projection_read (k:=k) G l r) y).symm)

#print axioms pairEquiv_symm_at
#print axioms pair_projection_read
#print axioms pairProjection_ext
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor

