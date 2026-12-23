import HigherReconstruction.PaperJoins.Sec053OriginalLHPhysicalRawWindowReads
import HigherReconstruction.PaperJoins.Sec053OriginalLHEvenSourceSameMark
import HigherReconstruction.PaperJoins.Sec053OriginalLHNormalizedPhysicalTwo

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHArityCone HHPrimitive
open PeifferLinear PeifferBridge TwoTerm

universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

private theorem actualFullGrade53 (w : List F.frame.I) (ne : w ≠ []) :
    (basis W).ev (F.up.f w) ∈ (full W).W (degree F.frame.wt w + 1) := by
  let t := originalPeifferTransition51 W F
  have g := ((basis W).strict (augmentation W)).grade ((COS.taylor (presentation W) t).grade w)
  rw [(presentation W).taylorQ_word t w ne] at g
  exact g

private theorem evenWordSlot53 (i : F.frame.I) (hi : F.frame.wt i = -1) :
    unwrap (balanced W) (originalLHPhysicalRows53 W F (word [i])) =
      (originalEvenRead53 W ((basis W).ev (F.up.f [i])),0) := by
  have gr : (basis W).ev (F.up.f [i]) ∈ (full W).W 0 := by
    simpa [degree,hi] using actualFullGrade53 W F [i] (by simp)
  change (basis W).ev (F.up.f [i]) ∈ W.signedPiece 0 at gr
  rw [W.signed_nonpos (by decide : (0:ℤ) ≤ 0)] at gr
  change unwrap (balanced W) ((originalPhysicalWindowInverse53 W).alg
    (originalWindowRows53 W F (word [i]))) = _
  rw [originalWindowRows_word53 W F [i] (by simp)]
  exact originalPhysicalWindowEvenRaw53 W _ gr

private theorem oddWordSlot53 (i j : F.frame.I)
    (hi : F.frame.wt i = -1) (hj : F.frame.wt j = -1) :
    unwrap (balanced W) (originalLHPhysicalRows53 W F (word [i,j])) =
      (0,W.words.π (W.out1 ((basis W).ev (F.up.f [i,j])))) := by
  have gr : (basis W).ev (F.up.f [i,j]) ∈ (full W).W (-1) := by
    simpa [degree,hi,hj] using actualFullGrade53 W F [i,j] (by simp)
  change (basis W).ev (F.up.f [i,j]) ∈ W.signedPiece (-1) at gr
  rw [W.signed_nonpos (by decide : (-1:ℤ) ≤ 0)] at gr
  change unwrap (balanced W) ((originalPhysicalWindowInverse53 W).alg
    (originalWindowRows53 W F (word [i,j]))) = _
  rw [originalWindowRows_word53 W F [i,j] (by simp)]
  exact originalPhysicalWindowOddRaw53 W _ gr

/-- Chain-level unary read for arbitrary ordinary input, before projection to H0. -/
theorem originalLHPhysicalEvenSourceOne53 (a : W.words.fragment.H0) :
    unwrap (balanced W) (originalLHPhysicalRows53 W F
      (letter (originalLHEvenSource53 W F a))) = (originalLHSigma53 W F a,0) := by
  let M := originalPeifferMinimal51 W F
  let E := originalLHEvenSource53 W F
  let read : Words k F.frame.I →ₗ[k] Λ × W.words.D :=
    (unwrap (balanced W)).toLinearMap.comp (originalLHPhysicalRows53 W F)
  let l := read.comp (letter.comp E)
  let r := (LinearMap.inl k Λ W.words.D).comp (originalLHSigma53 W F)
  have maps : l = r := by
    apply originalLHOrdinaryExt53 W F
    intro i
    change unwrap (balanced W) (originalLHPhysicalRows53 W F
      (letter (originalLHEvenSource53 W F (M.proj (Finsupp.single i 1))))) =
      (originalLHSigma53 W F (M.proj (Finsupp.single i 1)),0)
    by_cases hi : F.frame.wt i = -1
    · have si := originalLHSigma_fromEvenSource53 W F (M.proj (Finsupp.single i 1))
      rw [originalLHEvenSource_single53 W F i hi,unary_single] at si
      rw [originalLHEvenSource_single53 W F i hi,letter_single,one_smul,evenWordSlot53 W F i hi,si]
    · rw [M.projGrade i hi]
      apply Prod.ext <;> simp
  exact LinearMap.congr_fun maps a

set_option maxHeartbeats 800000 in
set_option maxRecDepth 6200 in
/-- In the same literal good quotient, the second Taylor value is (0,-v)
for every ordinary pair. It need not be a cycle. -/
theorem originalLHPhysicalEvenSourcePair53 (a b : W.words.fragment.H0) :
    unwrap (balanced W) (originalLHPhysicalRows53 W F
      (letter (originalLHEvenSource53 W F a) * letter (originalLHEvenSource53 W F b))) =
      (0,-originalLHOrdinaryTwo53 W F a b) := by
  let M := originalPeifferMinimal51 W F
  let E := originalLHEvenSource53 W F
  let read : Words k F.frame.I →ₗ[k] Λ × W.words.D :=
    (unwrap (balanced W)).toLinearMap.comp (originalLHPhysicalRows53 W F)
  let l : W.words.fragment.H0 →ₗ[k] W.words.fragment.H0 →ₗ[k] Λ × W.words.D :=
    ((LinearMap.mul k (Words k F.frame.I)).compl₁₂ (letter.comp E) (letter.comp E)).compr₂ read
  let r : W.words.fragment.H0 →ₗ[k] W.words.fragment.H0 →ₗ[k] Λ × W.words.D :=
    (-(originalLHOrdinaryTwo53 W F)).compr₂ (LinearMap.inr k Λ W.words.D)
  have maps : l = r := by
    apply originalLHOrdinaryExt53 W F
    intro i
    apply originalLHOrdinaryExt53 W F
    intro j
    change unwrap (balanced W) (originalLHPhysicalRows53 W F
      (letter (originalLHEvenSource53 W F (M.proj (Finsupp.single i 1))) *
       letter (originalLHEvenSource53 W F (M.proj (Finsupp.single j 1))))) =
      (0,-originalLHOrdinaryTwo53 W F (M.proj (Finsupp.single i 1)) (M.proj (Finsupp.single j 1)))
    by_cases hi : F.frame.wt i = -1
    · by_cases hj : F.frame.wt j = -1
      · have pair : (word [i] : Words k F.frame.I) * word [j] = word [i,j] :=
          (word_append [i] [j]).symm
        have v : originalLHOrdinaryTwo53 W F (M.proj (Finsupp.single i 1)) (M.proj (Finsupp.single j 1)) =
            -(W.words.π (W.out1 ((basis W).ev (F.up.f [i,j])))) := by
          change originalLHTwoPhysical53 W F (originalLHEvenSource53 W F (M.proj (Finsupp.single i 1)))
            (originalLHEvenSource53 W F (M.proj (Finsupp.single j 1))) = _
          rw [originalLHEvenSource_single53 W F i hi,originalLHEvenSource_single53 W F j hj]
          exact originalLHTwoPhysical_single53 W F i j
        have wij :
            letter (originalLHEvenSource53 W F (M.proj (Finsupp.single i 1))) *
              letter (originalLHEvenSource53 W F (M.proj (Finsupp.single j 1))) =
              word [i,j] := by
          rw [originalLHEvenSource_single53 W F i hi, originalLHEvenSource_single53 W F j hj]
          simpa only [letter_single,one_smul] using pair
        have n : W.words.π (W.out1 ((basis W).ev (F.up.f [i,j]))) =
            -originalLHOrdinaryTwo53 W F (M.proj (Finsupp.single i 1))
              (M.proj (Finsupp.single j 1)) :=
          ((congrArg (fun d : W.words.D => -d) v).trans (neg_neg _)).symm
        exact (congrArg (fun w : Words k F.frame.I =>
          unwrap (balanced W) (originalLHPhysicalRows53 W F w)) wij).trans
          ((oddWordSlot53 W F i j hi hj).trans
            (congrArg (fun d : W.words.D => ((0:Λ),d)) n))
      · rw [M.projGrade j hj]
        apply Prod.ext <;> simp
    · rw [M.projGrade i hi]
      apply Prod.ext <;> simp
  exact DFunLike.congr_fun (DFunLike.congr_fun maps a) b

#print axioms originalLHPhysicalEvenSourceOne53
#print axioms originalLHPhysicalEvenSourcePair53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
end