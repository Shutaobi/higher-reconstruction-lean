import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarWordLinearExt21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetector21

/-! A check on all original pure left/right word contexts extends to
arbitrary finite-support multipliers, by the two linear variables of
the same raw sandwich. The detector, its fixed ordered degree and its
target quotient are unchanged. No RingQuot closure is used here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeCOSOrderedRawDetector_leftArgument21 (i j : Slot.{0}) (n : ℤ)
    (x b : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₗ[K]
      RelativeCOSOrderedWordQuotient21 S K i j n where
  toFun a := relativeCOSOrderedRawDetector21 S K i j n (a * x * b)
  map_add' a c := by
    rw [add_mul, add_mul, map_add]
  map_smul' r a := by
    change relativeCOSOrderedRawDetector21 S K i j n ((r • a) * x * b) =
      r • relativeCOSOrderedRawDetector21 S K i j n (a * x * b)
    rw [smul_mul_assoc, smul_mul_assoc, map_smul]

def relativeCOSOrderedRawDetector_rightArgument21 (i j : Slot.{0}) (n : ℤ)
    (a x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₗ[K]
      RelativeCOSOrderedWordQuotient21 S K i j n where
  toFun b := relativeCOSOrderedRawDetector21 S K i j n (a * x * b)
  map_add' b c := by
    rw [mul_add, map_add]
  map_smul' r b := by
    change relativeCOSOrderedRawDetector21 S K i j n (a * x * (r • b)) =
      r • relativeCOSOrderedRawDetector21 S K i j n (a * x * b)
    rw [mul_smul_comm, map_smul]

abbrev RelativeCOSOrderedRawDetectorPureContexts21 (i j : Slot.{0}) (n : ℤ)
    (x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) : Prop :=
  ∀ pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)),
    relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K pre * x * rawCobBlockWord21 K post) =
      relativeCOSOrderedRawDetector21 S K i j n (rawCobBlockWord21 K pre * y * rawCobBlockWord21 K post)

theorem relativeCOSOrderedRawDetector_fullContexts_ofPure21 (i j : Slot.{0}) (n : ℤ)
    {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h : RelativeCOSOrderedRawDetectorPureContexts21 S K i j n x y)
    (a b : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeCOSOrderedRawDetector21 S K i j n (a * x * b) =
      relativeCOSOrderedRawDetector21 S K i j n (a * y * b) := by
  have hr (pre : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
      relativeCOSOrderedRawDetector_rightArgument21 S K i j n (rawCobBlockWord21 K pre) x =
      relativeCOSOrderedRawDetector_rightArgument21 S K i j n (rawCobBlockWord21 K pre) y := by
    apply rawCobBlockWordLinear_ext21
    exact h pre
  have hl : relativeCOSOrderedRawDetector_leftArgument21 S K i j n x b =
      relativeCOSOrderedRawDetector_leftArgument21 S K i j n y b := by
    apply rawCobBlockWordLinear_ext21
    intro pre
    exact LinearMap.congr_fun (hr pre) b
  exact LinearMap.congr_fun hl a

abbrev RelativeCOSOrderedRawDetectorPureRelData21 (i j : Slot.{0}) (n : ℤ) : Prop :=
  ∀ {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)},
    RelativeNormalBlockRel21 S K x y →
      RelativeCOSOrderedRawDetectorPureContexts21 S K i j n x y

theorem relativeCOSOrderedRawDetector_relFullContexts21 (i j : Slot.{0}) (n : ℤ)
    (h : RelativeCOSOrderedRawDetectorPureRelData21 S K i j n)
    {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (r : RelativeNormalBlockRel21 S K x y)
    (a b : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeCOSOrderedRawDetector21 S K i j n (a * x * b) =
      relativeCOSOrderedRawDetector21 S K i j n (a * y * b) :=
  relativeCOSOrderedRawDetector_fullContexts_ofPure21 S K i j n (h r) a b

#print axioms relativeCOSOrderedRawDetector_leftArgument21
#print axioms relativeCOSOrderedRawDetector_rightArgument21
#print axioms relativeCOSOrderedRawDetector_fullContexts_ofPure21
#print axioms RelativeCOSOrderedRawDetectorPureRelData21
#print axioms relativeCOSOrderedRawDetector_relFullContexts21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
