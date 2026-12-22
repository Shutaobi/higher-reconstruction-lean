import HigherReconstruction.PeifferBarEdges
import HigherReconstruction.HHCOSWindow

/-!
# The first good window of a graded algebra and its two-term fragment
Here we use the literal truncation of the total dg algebra:
nonpositive subalgebra (cycles in degree 0) followed by quotient.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

open PeifferLinear PeifferBridge TwoTerm HHPrimitive HHBarMap.DGSide
namespace Windows
variable {R : Type u} [Ring R] [Algebra k R] (W : GoodDGCut.Model k R)
  (h : DirectSum.IsInternal W.gr.C)


theorem sign_nat (k : Type u) [Field k] (j : ℤ) :
    koszulSign k j = (-1:k)^j.natAbs := by
  rw [koszulSign]; split
  · exact ((show Even j.natAbs from Nat.even_iff.mpr (by omega)).neg_one_pow).symm
  · exact ((show Odd j.natAbs from Nat.odd_iff.mpr (by omega)).neg_one_pow).symm

def dg : COS.AlgebraDG k where
  T := R
  W := W.gr.C
  d := W.gr.d
  valid := {
    grading := h
    unit := W.one₀
    product := W.mulC
    shift := W.gr.shift
    square := W.gr.sq
    leibniz := by intro i x hx y; rw [sign_nat]; exact W.leibniz hx y }

theorem signedInternal (X : HAdjoin.Data k R) : DirectSum.IsInternal X.cutModel.gr.C := by
  change DirectSum.IsInternal X.signedPiece
  apply internal_of_weight_projection X.signedPiece
    (fun i => if i ≤ 0 then X.coeffAt i.natAbs else 0)
  · apply top_unique
    rw [← X.piece_span]
    refine iSup_le fun i => le_iSup_of_le (-(i:ℤ)) ?_
    rw [X.signed_nonpos (by omega),Int.natAbs_neg,Int.natAbs_natCast]
  · intro i x hx
    by_cases hi : i ≤ 0
    · rw [X.signed_nonpos hi] at hx
      rw [if_pos hi,X.coeffAt_piece _ x hx,if_pos rfl]
    · rw [X.signed_pos (by omega),Submodule.mem_bot] at hx
      rw [hx,map_zero]
  · intro i j ne x hx
    by_cases hi : i ≤ 0
    · by_cases hj : j ≤ 0
      · rw [X.signed_nonpos hj] at hx
        rw [if_pos hi,X.coeffAt_piece _ x hx,if_neg (by omega)]
      · rw [X.signed_pos (by omega),Submodule.mem_bot] at hx
        rw [hx,map_zero]
    · rw [if_neg hi]; rfl

abbrev first := (dg W h).window (-1)

theorem piece (i : ℤ) : (dg W h).piece i = W.cut.C i := by
  rcases lt_trichotomy i 0 with hi|hi|hi
  · rw [(dg W h).tau_neg hi,CompletedFiltration.truncate_neg _ hi]; rfl
  · subst i; rw [CompletedFiltration.truncate_zero]; rfl
  · rw [CompletedFiltration.truncate_pos _ hi]
    simp only [COS.AlgebraDG.piece,if_neg hi.not_gt,if_neg hi.ne',inf_bot_eq]

def into (i : ℤ) : W.cut.C i →ₗ[k] (dg W h).sub where
  toFun x := ⟨x.val,(dg W h).piece_le i ((piece W h i).symm.le x.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem into_mem {i : ℤ} (x : W.cut.C i) :
    into W h i x ∈ (dg W h).neg.D.W i :=
  (piece W h i).symm.le x.property

def elem (i : ℤ) : W.cut.C i →ₗ[k] (first W h).T :=
  ((dg W h).neg.projCut (-1)).toLinearMap.comp (into W h i)

theorem elem_mem {i : ℤ} (x : W.cut.C i) : elem W h i x ∈ (first W h).W i :=
  (dg W h).neg.trunc_mem (-1) (into_mem W h x)

theorem elem_repr {i : ℤ} {z : (first W h).T} (hz : z ∈ (first W h).W i) :
    ∃ x : W.cut.C i, elem W h i x = z := by
  obtain ⟨x,hx,rfl⟩ := (dg W h).neg.trunc_repr (-1) hz
  exact ⟨⟨x.val,(piece W h i).le hx⟩,rfl⟩

theorem elem_mul {i j : ℤ} (x : W.cut.C i) (y : W.cut.C j) :
    elem W h i x * elem W h j y =
      elem W h (i+j) ⟨x.val * y.val, W.cut_mul x.property y.property⟩ :=
  (map_mul ((dg W h).neg.projCut (-1)) (into W h i x) (into W h j y)).symm

theorem elem_d {i : ℤ} (x : W.cut.C i) :
    (first W h).d (elem W h i x) =
      elem W h (i+1) ⟨W.gr.d x.val,W.cut.shift x.property⟩ := rfl

theorem elem_deep (x : W.deep) : elem W h (-2) x = 0 :=
  (dg W h).neg.projCut_below (-1) (by decide : (-2:ℤ) < -1) (into_mem W h x)

theorem elem_odd (x : W.odd) :
    elem W h (-1) x = 0 ↔ ∃ y : W.deep, W.d₂ y = x := by
  change (dg W h).neg.projCut (-1) (into W h (-1) x) = 0 ↔ _
  rw [(dg W h).neg.projCut_at (-1) (into_mem W h x)]
  constructor
  · rintro ⟨y,hy,e⟩
    exact ⟨⟨y.val,(piece W h (-2)).le hy⟩,Subtype.ext (congrArg (fun t : (dg W h).sub => t.val) e)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨into W h (-2) y,into_mem W h y,rfl⟩

theorem elem_top (x : W.cut.C 0) : elem W h 0 x = 0 ↔ x = 0 := by
  change (dg W h).neg.projCut (-1) (into W h 0 x) = 0 ↔ _
  rw [(dg W h).neg.projCut_above (-1) (by decide : (-1:ℤ)<0) (into_mem W h x)]
  exact ⟨fun e => Subtype.ext (congrArg (fun t : (dg W h).sub => t.val) e),fun e => by rw [e,map_zero]⟩

#print axioms dg
#print axioms signedInternal
#print axioms elem_repr
#print axioms elem_odd
#print axioms elem_top
end Windows
end HigherReconstruction.PeifferBar

