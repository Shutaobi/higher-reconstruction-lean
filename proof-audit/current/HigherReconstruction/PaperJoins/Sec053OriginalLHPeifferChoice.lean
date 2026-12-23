import HigherReconstruction.PaperJoins.Sec053OriginalLHNormalizedPhysicalTwo
import HigherReconstruction.PaperJoins.Sec053OriginalLHEvenSourceSameMark

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHPrimitive
open PeifferLinear PeifferBridge

universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

private theorem read_single53 (i : F.frame.I) (hi : F.frame.wt i = -1) :
    originalEvenRead53 W ((basis W).ev (F.up.f [i])) =
      originalLHSigma53 W F ((originalPeifferMinimal51 W F).proj (Finsupp.single i 1)) := by
  have h := originalLHSigma_fromEvenSource53 W F
    ((originalPeifferMinimal51 W F).proj (Finsupp.single i 1))
  rwa [originalLHEvenSource_single53 W F i hi,unary_single] at h

private theorem physicalBasisDefect53 (i j : F.frame.I)
    (hi : F.frame.wt i = -1) (hj : F.frame.wt j = -1) :
    W.words.bd (originalLHOrdinaryTwo53 W F
        ((originalPeifferMinimal51 W F).proj (Finsupp.single i 1))
        ((originalPeifferMinimal51 W F).proj (Finsupp.single j 1))) =
    originalLHSigma53 W F ((originalPeifferMinimal51 W F).proj (Finsupp.single i 1)) *
      originalLHSigma53 W F ((originalPeifferMinimal51 W F).proj (Finsupp.single j 1)) -
    originalLHSigma53 W F (((originalPeifferMinimal51 W F).proj (Finsupp.single i 1)) *
      ((originalPeifferMinimal51 W F).proj (Finsupp.single j 1))) := by
  let M := originalPeifferMinimal51 W F
  have row : originalLHOrdinaryTwo53 W F (M.proj (Finsupp.single i 1)) (M.proj (Finsupp.single j 1)) =
      -(W.words.π (W.out1 ((basis W).ev (F.up.f [i,j])))) := by
    change originalLHTwoPhysical53 W F (originalLHEvenSource53 W F (M.proj (Finsupp.single i 1)))
      (originalLHEvenSource53 W F (M.proj (Finsupp.single j 1))) = _
    rw [originalLHEvenSource_single53 W F i hi, originalLHEvenSource_single53 W F j hj]
    exact originalLHTwoPhysical_single53 W F i j
  have tail : originalEvenRead53 W ((basis W).ev (unary F.up.f (F.m [i,j]))) =
      -originalLHSigma53 W F (M.proj (Finsupp.single i 1) * M.proj (Finsupp.single j 1)) := by
    simp only [M, originalLHEvenSource_binary53 W F i j hi hj, map_neg, originalLHSigma_fromEvenSource53]
  rw [row,originalLHBinaryPhysicalDefect53 W F i j hi hj,read_single53 W F i hi,
    read_single53 W F j hj,tail,sub_eq_add_neg]

/-- Physical, ordered second row of one given F, on all ordinary pairs. -/
theorem originalLHOrdinaryTwo_defect53 (a b : W.words.fragment.H0) :
    W.words.bd (originalLHOrdinaryTwo53 W F a b) =
      originalLHSigma53 W F a * originalLHSigma53 W F b - originalLHSigma53 W F (a*b) := by
  let M := originalPeifferMinimal51 W F
  have maps : (originalLHOrdinaryTwo53 W F).compr₂ W.words.bd =
      Extension.liftDefect (originalLHSigma53 W F) LinearMap.id := by
    apply originalLHOrdinaryExt53 W F
    intro i
    apply originalLHOrdinaryExt53 W F
    intro j
    change W.words.bd (originalLHOrdinaryTwo53 W F
        (M.proj (Finsupp.single i 1)) (M.proj (Finsupp.single j 1))) =
      originalLHSigma53 W F (M.proj (Finsupp.single i 1)) *
        originalLHSigma53 W F (M.proj (Finsupp.single j 1)) -
      originalLHSigma53 W F (M.proj (Finsupp.single i 1) * M.proj (Finsupp.single j 1))
    by_cases hi : F.frame.wt i = -1
    · by_cases hj : F.frame.wt j = -1
      · exact physicalBasisDefect53 W F i j hi hj
      · rw [M.projGrade j hj]
        simp
    · rw [M.projGrade i hi]
      simp
  exact DFunLike.congr_fun (DFunLike.congr_fun maps a) b

/-- The actual even F-one and minus F-two, together, for the original Q.
No section, lift, comparison, Hochschild class equation or new marking is an input. -/
def originalLHPeifferChoice53 : (balanced W).Choice where
  σ := originalLHSigma53 W F
  lift := originalLHSigma_quotient53 W F
  unital := originalLHSigma_one53 W F
  v := originalLHOrdinaryTwo53 W F
  defect := originalLHOrdinaryTwo_defect53 W F
  normL := originalLHOrdinaryTwo_normL53 W F
  normR := originalLHOrdinaryTwo_normR53 W F

theorem originalLHPeifferChoice_two53 (a b : W.words.fragment.H0) :
    (originalLHPeifferChoice53 W F).v a b =
      -(W.words.π (W.out1 ((basis W).ev (taylor F.up.f
        (letter (F.frame.mark.symm (DFinsupp.single 0 ((fullH0 W).symm a))) *
         letter (F.frame.mark.symm (DFinsupp.single 0 ((fullH0 W).symm b)))))))) := by
  change originalLHTwoPhysical53 W F (originalLHEvenSource53 W F a) (originalLHEvenSource53 W F b) = _
  rw [originalLHTwoPhysical_read53,originalLHEvenSource_mark53 W F a,originalLHEvenSource_mark53 W F b]

#print axioms originalLHOrdinaryTwo_defect53
#print axioms originalLHPeifferChoice53
#print axioms originalLHPeifferChoice_two53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
end