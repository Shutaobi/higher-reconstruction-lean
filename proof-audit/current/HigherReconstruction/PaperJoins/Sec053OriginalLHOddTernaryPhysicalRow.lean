import HigherReconstruction.PaperJoins.Sec053OriginalLHFirstOddTernary
import HigherReconstruction.PaperJoins.Sec053OriginalLHEvenSourceBinary
import HigherReconstruction.PaperJoins.Sec053OriginalLHPhysicalRawWindowReads

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarVariation HHBarMap HHPrimitive
open PeifferLinear PeifferBridge
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

/-- Chain-level version of the original singleton read, for a vector of letters. -/
private theorem oneOriginalWindow53 (y : Letters k F.frame.I) :
    originalWindowRows53 W F (letter y) =
      (originalFullWindowProjection53 W).alg ((basis W).ev (unary F.up.f y)) := by
  let L := (originalWindowRows53 W F).comp (letter (k:=k) (A:=F.frame.I))
  let R := (originalFullWindowProjection53 W).alg.toLinearMap.comp
    ((basis W).ev.toLinearMap.comp (unary F.up.f))
  have both : L = R := by
    apply Finsupp.lhom_ext
    intro i r
    have atom : L (Finsupp.single i 1) = R (Finsupp.single i 1) := by
      change originalWindowRows53 W F (letter (Finsupp.single i 1)) =
        (originalFullWindowProjection53 W).alg ((basis W).ev (unary F.up.f (Finsupp.single i 1)))
      rw [letter_single,one_smul,unary_single]
      exact originalWindowRows_word53 W F [i] (by simp)
    have se : Finsupp.single i r = r • Finsupp.single i (1:k) := by simp
    change L (Finsupp.single i r) = R (Finsupp.single i r)
    rw [se,map_smul,map_smul,atom]
  exact LinearMap.congr_fun both y

/-- Actual representative in the square-zero realization, using the literal
F₁ cycle and the marked inverse on chains, not just its cohomology class. -/
theorem originalLHPhysicalOddFromSupported53 (y : Letters k F.frame.I)
    (hy : y ∈ Finsupp.supported k k {i : F.frame.I | F.frame.wt i = -2}) :
    unwrap (balanced W) (originalLHPhysicalRows53 W F (letter y)) =
      (0,((fullHminus W).symm ((F.frame.mark y) (-1))).val) := by
  let h := (F.frame.mark y) (-1)
  let r := (basis W).ev (unary F.up.f y)
  have inv : y = F.frame.mark.symm (DFinsupp.single (-1) h) :=
    (F.frame.mark.symm_apply_apply y).symm.trans
      (congrArg F.frame.mark.symm (originalLHSourceOddMarkPure53 W F y hy))
  have sectionRead : r = (F.up.s (-1) h).val :=
    (congrArg (fun v : Letters k F.frame.I => (basis W).ev (unary F.up.f v)) inv).trans
      (fibreUpSectionValue51 F (-1) h)
  have grade : r ∈ (full W).W (-1) := by
    rw [sectionRead]
    exact (F.up.s (-1) h).property.1
  change r ∈ W.signedPiece (-1) at grade
  have piece : r ∈ W.piece 1 := by
    rw [W.signed_nonpos (by decide : (-1 : ℤ) ≤ 0)] at grade
    exact grade
  change unwrap (balanced W) ((originalPhysicalWindowInverse53 W).alg
    (originalWindowRows53 W F (letter y))) = _
  rw [oneOriginalWindow53 W F y]
  exact (originalPhysicalWindowOddRaw53 W r piece).trans
    (congrArg (fun q => ((0 : Λ),q)) (originalLHOddUnaryFromSource53 W F y hy))

/-- The odd term in the genuine three-even identity on the marked A classes.
Its sign is explicitly opposite to the already-defined ordinary m₃ kernel. -/
theorem originalLHOddTernaryPhysicalRow53 (a b c : W.words.fragment.H0) :
    let E := (LinearEquiv.ofBijective (originalPeifferMinimal51 W F).zeroCoordinates
      (originalPeifferZeroCoordinates51 W F)).symm
    let Y := taylor F.m (letter (originalLHEvenSource53 W F a) *
      letter (originalLHEvenSource53 W F b) * letter (originalLHEvenSource53 W F c))
    unwrap (balanced W) (originalLHPhysicalRows53 W F (letter Y)) =
      (0,-(originalLHFirstOddTernary53 W F (E a) (E b) (E c)).val) := by
  let E := (LinearEquiv.ofBijective (originalPeifferMinimal51 W F).zeroCoordinates
    (originalPeifferZeroCoordinates51 W F)).symm
  let Y := taylor F.m (letter (originalLHEvenSource53 W F a) *
    letter (originalLHEvenSource53 W F b) * letter (originalLHEvenSource53 W F c))
  have odd := originalLHThreeEvenWindowOddSupport53 W F (E a) (E b) (E c)
  change unwrap (balanced W) (originalLHPhysicalRows53 W F (letter Y)) =
    (0,- -((fullHminus W).symm ((F.frame.mark Y) (-1))).val)
  rw [neg_neg]
  exact originalLHPhysicalOddFromSupported53 W F Y odd

#print axioms originalLHPhysicalOddFromSupported53
#print axioms originalLHOddTernaryPhysicalRow53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
