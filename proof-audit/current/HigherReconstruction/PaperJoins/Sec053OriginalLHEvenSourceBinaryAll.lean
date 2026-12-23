import HigherReconstruction.PaperJoins.Sec053OriginalLHEvenSourceBinary
import HigherReconstruction.PaperJoins.Sec053OriginalLHEvenSourceSameMark

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress

open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHPrimitive
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

/-- The actual m₂ row of this F on arbitrary ordinary classes, as an
equality of source vectors before applying either F₁ or cohomology. -/
theorem originalLHEvenSource_binary_all53 (a b : W.words.fragment.H0) :
    taylor F.m
      (letter (originalLHEvenSource53 W F a) * letter (originalLHEvenSource53 W F b)) =
      -originalLHEvenSource53 W F (a*b) := by
  let M := originalPeifferMinimal51 W F
  let E := originalLHEvenSource53 W F
  let l : W.words.fragment.H0 →ₗ[k] W.words.fragment.H0 →ₗ[k] Letters k F.frame.I :=
    ((LinearMap.mul k (Words k F.frame.I)).compl₁₂ (letter.comp E) (letter.comp E)).compr₂
      (taylor F.m)
  let r : W.words.fragment.H0 →ₗ[k] W.words.fragment.H0 →ₗ[k] Letters k F.frame.I :=
    -((LinearMap.mul k W.words.fragment.H0).compr₂ E)
  have pair (i j : F.frame.I) :
      taylor F.m (letter (Finsupp.single i (1:k)) * letter (Finsupp.single j (1:k))) =
        F.m [i,j] := by
    have h : (word [i] : Words k F.frame.I) * word [j] = word [i,j] :=
      (word_append [i] [j]).symm
    simp only [letter_single,one_smul,h,taylor_word]
  have maps : l = r := by
    apply originalLHOrdinaryExt53 W F
    intro i
    apply originalLHOrdinaryExt53 W F
    intro j
    change taylor F.m
      (letter (originalLHEvenSource53 W F (M.proj (Finsupp.single i 1))) *
       letter (originalLHEvenSource53 W F (M.proj (Finsupp.single j 1)))) =
      -originalLHEvenSource53 W F (M.proj (Finsupp.single i 1) * M.proj (Finsupp.single j 1))
    by_cases hi : F.frame.wt i = -1
    · by_cases hj : F.frame.wt j = -1
      · rw [originalLHEvenSource_single53 W F i hi, originalLHEvenSource_single53 W F j hj, pair]
        exact originalLHEvenSource_binary53 W F i j hi hj
      · rw [M.projGrade j hj]
        simp
    · rw [M.projGrade i hi]
      simp
  exact DFunLike.congr_fun (DFunLike.congr_fun maps a) b

#print axioms originalLHEvenSource_binary_all53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
end