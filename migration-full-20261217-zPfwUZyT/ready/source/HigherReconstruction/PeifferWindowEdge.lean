import HigherReconstruction.PeifferWindowMul

/-! # A strict dg isomorphism, on the nose over every retained coefficient -/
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


theorem alg_apply (z : Total (extn W)) :
    alg W h z = even W h (unwrap (extn W) z).1 + odd W h (unwrap (extn W) z).2 := rfl

theorem alg_injective : Function.Injective (alg W h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  rw [alg_apply] at hz
  have he := congrArg ((first W h).projection 0) hz
  rw [map_add,(first W h).hit (even_mem W h _),
    (first W h).miss (by decide : (-1:ℤ) ≠ 0) (odd_mem W h _),add_zero,map_zero] at he
  rw [he,zero_add] at hz
  apply (unwrap (extn W)).injective
  rw [map_zero]
  exact Prod.ext ((even_zero W h _).mp he) ((odd_zero W h _).mp hz)

variable (P : Chart k W.even W.fragment.D)
abbrev sourceDG := COS.side (side (extn W) P)

theorem alg_grade {i : ℤ} {z : Total (extn W)} (hz : z ∈ (sourceDG W P).W i) :
    alg W h z ∈ (first W h).W i := by
  have inc : (sourceDG W P).W i ≤ ((first W h).W i).comap (alg W h).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    rw [← hj]
    change fold W h (P.elt j) ∈ (first W h).W (P.g j + 1)
    cases j with
    | inl a =>
      rw [P.elt_left,fold_apply]
      change even W h (P.e a) + odd W h 0 ∈ (first W h).W 0
      rw [map_zero,add_zero]
      exact even_mem W h _
    | inr a =>
      rw [P.elt_right,fold_apply]
      change even W h 0 + odd W h (P.l a) ∈ (first W h).W (-1)
      rw [map_zero,zero_add]
      exact odd_mem W h _
  exact inc hz

theorem alg_chain (z : Total (extn W)) :
    alg W h ((sourceDG W P).d z) = (first W h).d (alg W h z) := by
  change alg W h ((side (extn W) P).dQ z) = _
  rw [alg_apply,side_d,alg_apply,map_add,even_d,odd_d,zero_add]
  exact (congrArg ((even W h ((extn W).bd (unwrap (extn W) z).2)) + ·)
    (map_zero (odd W h))).trans (add_zero _)

def strict : StrictDG (sourceDG W P).W (sourceDG W P).d (first W h).W (first W h).d where
  alg := alg W h
  grade hz := alg_grade W h P hz
  chain := alg_chain W h P

theorem pure_mem (x : W.even × W.fragment.D) {i : ℤ} (hx : InDegree x (i-1)) :
    (unwrap (extn W)).symm x ∈ (sourceDG W P).W i := by
  have hv := (side (extn W) P).weight_vec (P.ev.symm x) i fun t ht =>
    (congrArg (· + 1) (P.weight hx t ht)).trans (sub_add_cancel i 1)
  change (unwrap (extn W)).symm (P.ev (P.ev.symm x)) ∈ _ at hv
  rw [LinearEquiv.apply_symm_apply] at hv
  exact hv

theorem alg_repr (i : ℤ) (z : (first W h).T) (hz : z ∈ (first W h).W i) :
    ∃ x ∈ (sourceDG W P).W i, alg W h x = z := by
  by_cases hi : i < -1
  · rw [(dg W h).window_below (-1) i hi,Submodule.mem_bot] at hz
    exact ⟨0,Submodule.zero_mem _,(map_zero _).trans hz.symm⟩
  by_cases hj : 0 < i
  · rw [(dg W h).window_above (-1) i hj,Submodule.mem_bot] at hz
    exact ⟨0,Submodule.zero_mem _,(map_zero _).trans hz.symm⟩
  obtain ⟨x,rfl⟩ := elem_repr W h hz
  rcases show i = 0 ∨ i = -1 by omega with rfl|rfl
  · let a : W.even := ⟨x.val,x.property⟩
    refine ⟨(unwrap (extn W)).symm (a,0),pure_mem W P _ (by simp [InDegree]),?_⟩
    change even W h a + odd W h 0 = _
    rw [map_zero,add_zero]; rfl
  · refine ⟨(unwrap (extn W)).symm (0,W.fragment.π x),pure_mem W P _ (by simp [InDegree]),?_⟩
    change even W h 0 + odd W h (W.fragment.π x) = _
    rw [map_zero,zero_add,odd_π]

theorem graded_quasi {X Y : COS.AlgebraDG k} (f : StrictDG X.W X.d Y.W Y.d)
    (mono : Function.Injective f.alg)
    (onto : ∀ (i : ℤ) z, z ∈ Y.W i → ∃ x ∈ X.W i, f.alg x = z) :
    f.QuasiIso := by
  intro i
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    obtain ⟨x,rfl⟩ := (At.boundaries X.W X.d i).mkQ_surjective t
    rw [f.onH_mk,At.zero_iff] at ht
    obtain ⟨y,hy,e⟩ := ht
    obtain ⟨z,hz,rfl⟩ := onto _ y hy
    exact (At.zero_iff x).mpr ⟨z,hz,mono ((f.chain z).trans e)⟩
  · intro t
    obtain ⟨x,rfl⟩ := (At.boundaries Y.W Y.d i).mkQ_surjective t
    obtain ⟨z,hz,e⟩ := onto i x.val x.property.1
    have hz' : X.d z = 0 := mono ((f.chain z).trans
      ((congrArg Y.d e).trans ((show Y.d x.val = 0 from x.property.2).trans (map_zero _).symm)))
    refine ⟨(At.boundaries X.W X.d i).mkQ ⟨z,hz,hz'⟩,?_⟩
    rw [f.onH_mk]
    exact congrArg (At.boundaries Y.W Y.d i).mkQ (Subtype.ext e)

def edge : COS.Edge (sourceDG W P) (first W h) :=
  ⟨strict W h P, graded_quasi (X:=sourceDG W P) (Y:=first W h)
    (strict W h P) (alg_injective W h) (alg_repr W h P)⟩

include P in
theorem alg_bij : Function.Bijective (alg W h) := by
  refine ⟨alg_injective W h,?_⟩
  have top : (⨆ i, (first W h).W i) = ⊤ :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      (first W h).valid.grading).2
  have sur : ⊤ ≤ LinearMap.range (alg W h).toLinearMap := by
    rw [← top]
    refine iSup_le fun i => ?_
    intro z hz
    obtain ⟨x,_,e⟩ := alg_repr W h P i z hz
    exact ⟨x,e⟩
  exact fun z => sur (show z ∈ (⊤ : Submodule k (first W h).T) from Submodule.mem_top)

#print axioms alg_grade
#print axioms alg_chain
#print axioms alg_repr
#print axioms edge
#print axioms alg_bij
end Windows
end HigherReconstruction.PeifferBar

