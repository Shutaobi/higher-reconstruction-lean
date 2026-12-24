import HigherReconstruction.PaperJoins.Sec033ActualRelativeZeroOneRangeNativeScalarPolynomialIff
import HigherReconstruction.PaperJoins.Sec033ActualRelativeWindowMembershipFullCoefficientIff
import HigherReconstruction.PaperJoins.Sec031ActualAllSideStrictDROmegaLinesRecognition

/-! Insert a genuine original interval with two balanced complete rows
into the actual relative polynomial-form simplicial locus. That locus
keeps the same actual endpoints on every side, with the original
negative mixed form. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval
open DR.Simplicial
open scoped TensorProduct Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I) (j : Side) (M : ℤ)
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

abbrev RelativeTargetVert33 := {u : DR.Vert P j M // PeriodBalanced33 (Characteristic.Unfold.factor j.parity) u.val}

def relativeTargetPoints33 :
    RelativeTargetVert33 P j M ≃ (actualRelativeTargetWindows33 P j M).imageLocus33.obj 0 :=
  (actualSidePoints31 P j M).subtypeEquiv (fun u=>by
    rw [RelativeWindowOps33.zeroRange_nativePoint_iff33]
    simp only [actualSidePointWindowExact31]
    exact (relativeTargetWindow_all_iff33 P (DR.Hochschild.initial u)).symm)

set_option maxHeartbeats 2000000 in
/-- Name the actual target arc type before elaborating an interval
with many dependent window and coefficient arguments. -/
def relativeTargetArcType33 (u v : RelativeTargetVert33 P j M) : Type :=
  (actualRelativeTargetWindows33 P j M).imageLocus33.Arc
    (relativeTargetPoints33 P j M u) (relativeTargetPoints33 P j M v)


/-- The actual earlier interval equivalence reads its identical old
coefficient pair, not a separately chosen polynomial expression. -/
theorem actualSideArcReadsSameRows33 (u v : DR.Vert P j M)
    (q : DR.Hochschild.Omega u v) :
    intervalPairRead31 (actualSideOps31 P j M) ((actualSideLines31 u v) q).val.val = q.val := by
  let A := actualSideOps31 P j M
  change intervalPairRead31 A (intervalPairWrite31 A q.val)=q.val
  exact (intervalPairEquiv31 A).apply_symm_apply q.val

omit [CharZero k] in
/-- Restriction of an already constructed ambient arc in the same
image-defined relative locus. This lifting uses literal membership,
not existence of another homotopy. -/
theorem relativeImageArcLift33 {A : Ops k} (S : RelativeWindowOps33 A)
    (u v : S.imageLocus33.obj 0)
    (q : (locus A).Arc u.val v.val) (hq : S.zeroRange q.val.val) :
    Nonempty (S.imageLocus33.Arc u v) :=
  ⟨⟨⟨q.val,hq⟩,Subtype.ext q.property.1,Subtype.ext q.property.2⟩⟩

/-- Write the GIVEN original interval using the previously verified
original Hochschild array-to-polynomial interval equivalence. -/
def relativeTargetOldLine33 (u v : DR.Vert P j M) {a b : ℕ→Arrays P}
    (h : MCInterval P j M u.val v.val a b) : DR.Hochschild.Omega u v :=
  DR.Hochschild.write u v
    ⟨toPolys P j M 1 ⟨a,h.alpha⟩,toPolys P j M 0 ⟨b,h.beta⟩,
      (IntervalQuotient.interval_iff (DR.Hochschild.initial u)
        (DR.Hochschild.initial v)
        (⟨a,h.alpha⟩ : coeffSpace P j M 1)
        (⟨b,h.beta⟩ : coeffSpace P j M 0)).mp h⟩

theorem relativeTargetOldLineBalancedRows33 (u v : DR.Vert P j M) {a b : ℕ→Arrays P}
    (h : MCInterval P j M u.val v.val a b)
    (ha : ∀ n,PeriodBalanced33 (Characteristic.Unfold.factor j.parity) (a n))
    (hb : ∀ n,PeriodBalanced33 (Characteristic.Unfold.factor j.parity) (b n)) (m n : ℕ) :
    ((DR.Hochschild.coefficients P j M 1 (relativeTargetOldLine33 P j M u v h).val.1).val m n
        ∈ relativeTargetWindow33 P j M 1 m) ∧
    ((DR.Hochschild.coefficients P j M 0 (relativeTargetOldLine33 P j M u v h).val.2).val m n
        ∈ relativeTargetWindow33 P j M 0 m) := by
  let x : coeffSpace P j M 1 := ⟨a,h.alpha⟩
  let y : coeffSpace P j M 0 := ⟨b,h.beta⟩
  change ((DR.Hochschild.coefficients P j M 1
      ((DR.Hochschild.coefficients P j M 1).symm (toPolys P j M 1 x))).val m n
      ∈ relativeTargetWindow33 P j M 1 m) ∧
    ((DR.Hochschild.coefficients P j M 0
      ((DR.Hochschild.coefficients P j M 0).symm (toPolys P j M 0 y))).val m n
      ∈ relativeTargetWindow33 P j M 0 m)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact ⟨Submodule.mem_map.mpr ⟨IntervalQuotient.coeff x n,ha n,rfl⟩,
    Submodule.mem_map.mpr ⟨IntervalQuotient.coeff y n,hb n,rfl⟩⟩

/-- Preserve the actual relative coefficient range of the old line
when passing to the same HRForms arc. -/
theorem relativeTargetOldLineArcRange33 (u v : DR.Vert P j M)
    (q : DR.Hochschild.Omega u v)
    (h : ∀ m n,
      ((DR.Hochschild.coefficients P j M 1 q.val.1).val m n
        ∈ relativeTargetWindow33 P j M 1 m) ∧
      ((DR.Hochschild.coefficients P j M 0 q.val.2).val m n
        ∈ relativeTargetWindow33 P j M 0 m)) :
    (actualRelativeTargetWindows33 P j M).zeroRange ((actualSideLines31 u v) q).val.val := by
  let z : (actualSideOps31 P j M).Zero 1 := ((actualSideLines31 u v) q).val.val
  apply ((actualRelativeTargetWindows33 P j M).zeroRange_nativeInterval_iff33 z).mpr
  intro m n
  have hz : intervalPairRead31 (actualSideOps31 P j M) z = q.val :=
    actualSideArcReadsSameRows33 P j M u v q
  rw [hz]
  exact h m n

/-- The relative target arc itself is now composed of the actual
checked original line write, actual literal range, and generic
image-locus membership lifting. -/
theorem relativeNativeTargetArcOfInterval33 (u v : RelativeTargetVert33 P j M)
    {a b : ℕ→Arrays P} (h : MCInterval P j M u.val.val v.val.val a b)
    (ha : ∀ n,PeriodBalanced33 (Characteristic.Unfold.factor j.parity) (a n))
    (hb : ∀ n,PeriodBalanced33 (Characteristic.Unfold.factor j.parity) (b n)) :
    Nonempty (relativeTargetArcType33 P j M u v) := by
  let q := relativeTargetOldLine33 P j M u.val v.val h
  let z := (actualSideLines31 u.val v.val) q
  have hz := relativeTargetOldLineArcRange33 P j M u.val v.val q
    (relativeTargetOldLineBalancedRows33 P j M u.val v.val h ha hb)
  exact relativeImageArcLift33 (actualRelativeTargetWindows33 P j M)
    (relativeTargetPoints33 P j M u) (relativeTargetPoints33 P j M v) z hz

#print axioms relativeTargetPoints33
#print axioms actualSideArcReadsSameRows33
#print axioms relativeImageArcLift33
#print axioms relativeTargetOldLine33
#print axioms relativeTargetOldLineBalancedRows33
#print axioms relativeTargetOldLineArcRange33
#print axioms relativeNativeTargetArcOfInterval33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
