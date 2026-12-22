import HigherReconstruction.PaperJoins.Sec043OriginalFixedRelative
import HigherReconstruction.HHCOSCohomology
import HigherReconstruction.HHDGLeftCohomology

noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.HHBarMap HigherReconstruction.HHBarMap.DGSide

universe u
variable {k : Type u} [Field k] (X : Negative k) [Nontrivial X.D.T]

/-- The presentation and the original algebra have the same cohomology, in every degree.
The strict map used here is the identity on the original total algebra, not projCut 0. -/
def originalCohomRead43 (i : ℤ) :
    HHSemi.Cohom (originalDGSide X) i ≃ₗ[k] H X.D i :=
  (identify (originalDGSide X) i).trans
    (LinearEquiv.ofBijective (((HomBasis.choose X.D).strict (canonicalAug X)).onH i)
      ((HomBasis.choose X.D).qi (canonicalAug X) i))

theorem originalCohomRead_mk43 (i : ℤ) (x : HHSemi.cycles (originalDGSide X) i) :
    originalCohomRead43 X i (HHSemi.cls (originalDGSide X) i x) =
      (At.boundaries X.D.W X.D.d i).mkQ
        (((HomBasis.choose X.D).strict (canonicalAug X)).cycles i x) := by
  change (((HomBasis.choose X.D).strict (canonicalAug X)).onH i)
    (identify (originalDGSide X) i (HHSemi.cls (originalDGSide X) i x)) = _
  rw [identify_mk, StrictDG.onH_mk]

/-- The scalar is the marked class of the actual zero-degree multiplier;
the answer is represented by its literal left product in X.D.T. -/
theorem originalCohomRead_left43 (i : ℤ) (a : (originalDGSide X).weight 0)
    (x : HHSemi.cycles (originalDGSide X) i) :
    let q : HHSemi.Presents (originalDGSide X) := quotientPresents X (HomBasis.choose X.D)
    ∃ w : At.cycles X.D.W X.D.d i, w.val = a.val * x.val ∧
      originalCohomRead43 X i
        (@SMul.smul (X.Trunc 0) (HHSemi.Cohom (originalDGSide X) i)
          (q.leftModule i).toDistribMulAction.toMulAction.toSMul
          (X.projCut 0 a.val) (HHSemi.cls (originalDGSide X) i x)) =
        (At.boundaries X.D.W X.D.d i).mkQ w := by
  let q : HHSemi.Presents (originalDGSide X) := quotientPresents X (HomBasis.choose X.D)
  refine ⟨((HomBasis.choose X.D).strict (canonicalAug X)).cycles i
    (HHSemi.leftCycle (originalDGSide X) i a x), rfl, ?_⟩
  change originalCohomRead43 X i (HHSemi.leftCohom (originalDGSide X) i
    (q.rep ((originalDGSide X).π a.val)) (HHSemi.cls (originalDGSide X) i x)) = _
  rw [q.congr i (a := q.rep ((originalDGSide X).π a.val)) (b := a)
        (q.π_rep _) (HHSemi.cls (originalDGSide X) i x),
      HHSemi.left_apply, originalCohomRead_mk43]

#print axioms originalCohomRead43
#print axioms originalCohomRead_mk43
#print axioms originalCohomRead_left43
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end
