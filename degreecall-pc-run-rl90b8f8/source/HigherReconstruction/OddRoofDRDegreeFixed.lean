import HigherReconstruction.OddRoofDRDegreeSplit

/-! Descend the honest integer grading to the signed-invariant tensors. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IntegerGrade
open Finset DiscChart TargetAction InvariantCut Grid.Sym
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 145000

variable {k : Type} [Field k] (G : ℤ → Type)
  [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)] {n : ℕ}

local notation "T" => Tensor (k:=k) G n
local notation "J" => fixed (k:=k) G n
local notation "V" => DirectSum ℤ (fun _ => T)
local notation "ι" => DirectSum.lof k ℤ (fun _ => T)
local notation "π" => DirectSum.component k ℤ (fun _ => T)

theorem degreeSplit_act (ρ : Equiv.Perm (Fin n)) :
    (degreeSplit G).comp (act (k:=k) G ρ) =
      (DirectSum.lmap (fun _ : ℤ => act (k:=k) G ρ)).comp (degreeSplit G) := by
  apply PiTensorProduct.ext
  apply Mixed.glue_ext
  intro d x
  change degreeSplit G (act (k:=k) G ρ (TargetAction.pure G d x)) =
    DirectSum.lmap (fun _ : ℤ => act (k:=k) G ρ)
      (degreeSplit G (TargetAction.pure G d x))
  have e : (∑ i, (d ∘ ρ) i) = ∑ i, d i := Equiv.sum_comp ρ d
  rw [act_at,map_smul,
    degreeSplit_pure,degreeSplit_pure,DirectSum.lmap_lof,act_at,map_smul,e]

theorem degreeSplit_fixed (x : J) (p : ℤ) : degreeSplit G x.val p ∈ J := by
  apply (Action.stable_iff (TargetAction.signed (k:=k) G n) _).mpr
  intro ρ
  have hx : act (k:=k) G ρ x.val = x.val := (Action.stable_iff (TargetAction.signed (k:=k) G n) x.val).mp x.property ρ
  have h := LinearMap.congr_fun (degreeSplit_act G ρ) x.val
  rw [LinearMap.comp_apply,hx,LinearMap.comp_apply] at h
  exact (congrArg (π p) h).symm

def fixedPiece (n : ℕ) (p : ℤ) : Submodule k (fixed (k:=k) G n) :=
  (componentSpace (k:=k) G n p).comap (fixed (k:=k) G n).subtype

abbrev fixedFibre (n : ℕ) (p : ℤ) := ↥(fixedPiece (k:=k) G n p)
local notation "M" => fixedFibre (k:=k) G n

def readPiece (p : ℤ) : M p →ₗ[k] T :=
  (J).subtype.comp (fixedPiece (k:=k) G n p).subtype

def mergePieces : (⨁ p : ℤ, M p) →ₗ[k] J :=
  DirectSum.toModule k ℤ J (fun p => (fixedPiece (k:=k) G n p).subtype)

theorem merge_read :
    (degreeSplit G).comp ((J).subtype.comp (mergePieces G)) = DirectSum.lmap (readPiece G) := by
  apply DirectSum.linearMap_ext
  intro p
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,mergePieces,DirectSum.toModule_lof,DirectSum.lmap_lof]
  exact (degreeSplit_homogeneous G x.val.val).mp x.property

theorem merge_bijective : Function.Bijective (mergePieces (k:=k) (n:=n) G) := by
  constructor
  · intro x y h
    have hread : ∀ p, Function.Injective (readPiece (k:=k) (n:=n) G p) := by
      intro p
      exact (J).subtype_injective.comp (fixedPiece (k:=k) G n p).subtype_injective
    apply (DirectSum.lmap_injective (readPiece (k:=k) (n:=n) G)).mpr hread
    rw [← merge_read,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearMap.comp_apply,LinearMap.comp_apply,h]
  · intro x
    let t : V := degreeSplit G x.val
    let z (p : ℤ) : M p := ⟨⟨t p,degreeSplit_fixed G x p⟩,degreeSplit_mem G p x.val⟩
    let y := ∑ p ∈ t.support, DirectSum.lof k ℤ M p (z p)
    have h : DirectSum.lmap (readPiece (k:=k) (n:=n) G) y = t := by
      simp only [y,map_sum,DirectSum.lmap_lof]
      exact DirectSum.sum_support_of t
    refine ⟨y,Subtype.ext ?_⟩
    have back : Function.LeftInverse (collectDegrees (k:=k) (n:=n) G) (degreeSplit G) := by
      intro v
      exact LinearMap.congr_fun (collect_split (k:=k) (n:=n) G) v
    apply back.injective
    exact (LinearMap.congr_fun (merge_read (k:=k) G) y).trans h

noncomputable def integerDecomposition (n : ℕ) :
    (⨁ p : ℤ, ↥(fixedPiece (k:=k) G n p)) ≃ₗ[k] fixed (k:=k) G n :=
  LinearEquiv.ofBijective (mergePieces G) (merge_bijective G)

/-- The sign endomorphism is exactly the parity of the recovered integer
grading. The source version is obtained through source_parity_same. -/
theorem fixedPiece_parity {p : ℤ} (x : fixedPiece (k:=k) G n p) :
    parityFixed G n x.val = Weight.χ k p • x.val := by
  have hx : x.val.val ∈ componentSpace (k:=k) G n p := x.property
  unfold componentSpace at hx
  apply Subtype.ext
  refine LinearMap.eqOn_span (f:=TargetCoUnary.parity (k:=k) G n)
    (g:=Weight.χ k p • (LinearMap.id : T →ₗ[k] T)) ?_ hx
  rintro y ⟨d,hd,u,rfl⟩
  rw [TargetCoUnary.parity_at,LinearMap.smul_apply,LinearMap.id_apply,hd]

#print axioms fixedPiece_parity
#print axioms degreeSplit_act
#print axioms degreeSplit_fixed
#print axioms merge_read
#print axioms merge_bijective
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IntegerGrade
