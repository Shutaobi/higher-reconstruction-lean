import HigherReconstruction.PaperJoins.Sec053OriginalLHEvenSourceBinary
import HigherReconstruction.PaperJoins.Sec053OriginalLHInverseLabels

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress

open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHPrimitive
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

/-- A linear map on the original H0 is determined by the projected F-frame
letters. Surjectivity is supplied by the actual inverse on zeroLetters. -/
theorem originalLHOrdinaryExt53 {V : Type u} [AddCommGroup V] [Module k V]
    (l r : W.words.fragment.H0 →ₗ[k] V)
    (h : ∀ i, l ((originalPeifferMinimal51 W F).proj (Finsupp.single i 1)) =
      r ((originalPeifferMinimal51 W F).proj (Finsupp.single i 1))) : l = r := by
  let M := originalPeifferMinimal51 W F
  let ll := l.comp M.proj
  let rr := r.comp M.proj
  have e : ll = rr := by
    refine Finsupp.lhom_ext (φ := ll) (ψ := rr) ?_
    intro i c
    have hc : Finsupp.single i c = c • (Finsupp.single i (1:k)) := by simp
    calc
      ll (Finsupp.single i c) = c • ll (Finsupp.single i 1) := (congrArg ll hc).trans (map_smul ll c _)
      _ = c • rr (Finsupp.single i 1) := congrArg (fun z : V => c • z) (h i)
      _ = rr (Finsupp.single i c) := ((congrArg rr hc).trans (map_smul rr c _)).symm
  apply LinearMap.ext
  intro a
  have ee := LinearMap.congr_fun e (originalLHEvenSource53 W F a)
  change l ((originalPeifferMinimal51 W F).proj (originalLHEvenSource53 W F a)) =
    r ((originalPeifferMinimal51 W F).proj (originalLHEvenSource53 W F a)) at ee
  rwa [originalLHEvenSource_read53] at ee

omit [Nontrivial W.words.fragment.H0] in
private theorem homogeneousSingleZero53 {n : ℤ} (hn : n=0) (z : COS.H (full W) n) :
    (DFinsupp.single n z : Π₀ j : ℤ, COS.H (full W) j) =
      DFinsupp.single 0 ((DFinsupp.single n z : Π₀ j : ℤ, COS.H (full W) j) 0) := by
  subst n
  rw [DFinsupp.single_eq_same]

/-- The zero-coordinate inverse derived from the multiplication model is
literally the marked F-frame lift of the original full H0 class. -/
theorem originalLHEvenSource_mark53 (a : W.words.fragment.H0) :
    originalLHEvenSource53 W F a =
      F.frame.mark.symm (DFinsupp.single 0 ((fullH0 W).symm a)) := by
  let M := originalPeifferMinimal51 W F
  let r : W.words.fragment.H0 →ₗ[k] Letters k F.frame.I :=
    F.frame.mark.symm.toLinearMap.comp
      ((DFinsupp.lsingle (R:=k) (M:=fun n : ℤ => COS.H (full W) n) 0).comp
        (fullH0 W).symm.toLinearMap)
  have maps : originalLHEvenSource53 W F = r := by
    apply originalLHOrdinaryExt53 W F
    intro i
    change originalLHEvenSource53 W F (M.proj (Finsupp.single i 1)) =
      F.frame.mark.symm (DFinsupp.single 0 ((fullH0 W).symm (M.proj (Finsupp.single i 1))))
    by_cases hi : F.frame.wt i = -1
    · rw [originalLHEvenSource_single53 W F i hi]
      apply F.frame.mark.injective
      rw [LinearEquiv.apply_symm_apply]
      have h0 : (fullH0 W).symm (M.proj (Finsupp.single i 1)) =
          (F.frame.mark (Finsupp.single i 1)) 0 := by
        apply (fullH0 W).injective
        exact ((fullH0 W).apply_symm_apply _).trans (originalPeifferFirstProjection51 W F _)
      rw [h0]
      obtain ⟨v,hv⟩ := F.grade i
      rw [hv]
      exact homogeneousSingleZero53 W (by omega : F.frame.wt i + 1 = 0) v
    · rw [M.projGrade i hi]
      simp
  exact LinearMap.congr_fun maps a

theorem originalLHSigma_fromEvenSource53 (a : W.words.fragment.H0) :
    originalEvenRead53 W ((basis W).ev (unary F.up.f (originalLHEvenSource53 W F a))) =
      originalLHSigma53 W F a := by
  rw [originalLHEvenSource_mark53]
  exact (originalLHSigma_row53 W F a).symm

#print axioms originalLHEvenSource_mark53
#print axioms originalLHSigma_fromEvenSource53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
end