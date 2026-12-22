import HigherReconstruction.PaperJoins.Sec051OriginalPeifferFirstProjection
import Mathlib.LinearAlgebra.Finsupp.Supported

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress

open BarTriangular BarCoderivation BarVariation HHBarMap HHPrimitive
open scoped Classical
universe u

variable {k : Type u} [Field k] {X : Anchor.Live k} {P : Anchor.Local.Coordinates X}

private def labelsAtZero51 (F : Anchor.Local.Fibre P) : Set F.frame.I :=
  {a | F.frame.wt a = -1}

private theorem singleAtZero51 {n : ℤ} (hn : n = 0) (z : COS.H X.val n) :
    (DFinsupp.single n z : Π₀ j : ℤ, COS.H X.val j) =
      DFinsupp.single 0 ((DFinsupp.single n z : Π₀ j : ℤ, COS.H X.val j) 0) := by
  subst n
  rw [DFinsupp.single_eq_same]

private theorem projectionSquare51 (F : Anchor.Local.Fibre P) :
    F.frame.mark.toLinearMap.comp
      ((Finsupp.supported k k (labelsAtZero51 F)).subtype.comp
        (Finsupp.restrictDom k k (labelsAtZero51 F))) =
      (DFinsupp.lsingle (R := k) (M := fun j : ℤ => COS.H X.val j) 0).comp
        ((DFinsupp.lapply 0).comp F.frame.mark.toLinearMap) := by
  let lhs : (F.frame.I →₀ k) →ₗ[k] (Π₀ j : ℤ, COS.H X.val j) :=
    F.frame.mark.toLinearMap.comp ((Finsupp.supported k k (labelsAtZero51 F)).subtype.comp
      (Finsupp.restrictDom k k (labelsAtZero51 F)))
  let rhs : (F.frame.I →₀ k) →ₗ[k] (Π₀ j : ℤ, COS.H X.val j) :=
    (DFinsupp.lsingle (R := k) (M := fun j : ℤ => COS.H X.val j) 0).comp
      ((DFinsupp.lapply 0).comp F.frame.mark.toLinearMap)
  change lhs = rhs
  have onOne (a : F.frame.I) :
      lhs (Finsupp.single a (1:k)) = rhs (Finsupp.single a 1) := by
    change F.frame.mark ((Finsupp.restrictDom k k (labelsAtZero51 F)
        (Finsupp.single a (1:k))).val) = DFinsupp.single 0 ((F.frame.mark (Finsupp.single a 1)) 0)
    rw [Finsupp.restrictDom_apply]
    obtain ⟨z, hz⟩ := F.grade a
    by_cases ha : a ∈ labelsAtZero51 F
    · rw [Finsupp.filter_single_of_pos _ ha, hz]
      change F.frame.wt a = -1 at ha
      exact singleAtZero51 (X := X) (by omega) z
    · rw [Finsupp.filter_single_of_neg _ ha, map_zero, hz]
      change ¬ F.frame.wt a = -1 at ha
      rw [DFinsupp.single_eq_of_ne (show (0 : ℤ) ≠ F.frame.wt a + 1 by omega),
        DFinsupp.single_zero]
  refine Finsupp.lhom_ext (φ := lhs) (ψ := rhs) ?_
  intro a c
  have hc : Finsupp.single a c = c • (Finsupp.single a (1:k)) := by simp
  calc
    lhs (Finsupp.single a c) = c • lhs (Finsupp.single a 1) :=
      (congrArg lhs hc).trans (map_smul lhs c _)
    _ = c • rhs (Finsupp.single a 1) :=
      congrArg (fun z : (Π₀ j : ℤ, COS.H X.val j) => c • z) (onOne a)
    _ = rhs (Finsupp.single a c) := ((congrArg rhs hc).trans (map_smul rhs c _)).symm

private theorem zeroMarkBij51 (F : Anchor.Local.Fibre P) :
    Function.Bijective (fun x : Finsupp.supported k k (labelsAtZero51 F) =>
      (F.frame.mark x.val) 0) := by
  let S := labelsAtZero51 F
  let V := Finsupp.supported k k S
  have square (x : Letters k F.frame.I) :
      F.frame.mark ((Finsupp.restrictDom k k S x).val) = DFinsupp.single 0 ((F.frame.mark x) 0) :=
    LinearMap.congr_fun (projectionSquare51 F) x
  have fix₀ (x : V) : Finsupp.restrictDom k k S x.val = x :=
    LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (M := k) (R := k) S) x
  have pure₀ (x : V) : F.frame.mark x.val = DFinsupp.single 0 ((F.frame.mark x.val) 0) := by
    simpa only [fix₀ x] using square x.val
  constructor
  · intro x y e
    apply Subtype.ext
    apply F.frame.mark.injective
    exact (pure₀ x).trans ((congrArg (fun h : COS.H X.val 0 =>
      (DFinsupp.single 0 h : Π₀ j : ℤ, COS.H X.val j)) e).trans (pure₀ y).symm)
  · intro h
    let x := F.frame.mark.symm (DFinsupp.single 0 h)
    refine ⟨Finsupp.restrictDom k k S x, ?_⟩
    change (F.frame.mark ((Finsupp.restrictDom k k S x).val)) 0 = h
    have hx : F.frame.mark x = DFinsupp.single 0 h := F.frame.mark.apply_symm_apply _
    rw [square x, DFinsupp.single_eq_same, hx, DFinsupp.single_eq_same]

variable {Λ : Type u} [Ring Λ] [Algebra k Λ]

/-- Bijectivity of the actual first-up projection on exactly Model.zeroLetters,
before packaging the other fields of the minimal model or its transition. -/
theorem originalPeifferZeroCoordinates51 (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W)) :
    Function.Bijective
      ((((basis W).model (augmentation W)).proj.comp (unary F.up.f)).comp
        (Finsupp.supported k k {a : F.frame.I | F.frame.wt a = -1}).subtype) := by
  let V := Finsupp.supported k k (labelsAtZero51 F)
  change Function.Bijective (fun x : V => ((basis W).model (augmentation W)).proj
    (unary F.up.f x.val))
  have e : (fun x : V => ((basis W).model (augmentation W)).proj (unary F.up.f x.val)) =
      (fun x : V => fullH0 W ((F.frame.mark x.val) 0)) :=
    funext (fun x => originalPeifferFirstProjection51 W F x.val)
  rw [e]
  exact (fullH0 W).bijective.comp (zeroMarkBij51 F)

#print axioms originalPeifferZeroCoordinates51
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
