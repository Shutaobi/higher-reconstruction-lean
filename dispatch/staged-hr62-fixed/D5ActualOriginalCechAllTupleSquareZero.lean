import D5ActualOriginalCechAllTupleDoubleFaceZero
import D5ActualOriginalCechAllTupleLowDegreeSignedValue

/-! The degree-zero double differential on the full original tuple
complex is zero by exact pairwise cancellation along the same
singleton restrictions. Repeated triples are included. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
local notation "E" => nativeActualMeetEndModuleSheaf T

theorem nativeD5OriginalEndCechAllTupleDifferential_square_zero
    (b : NativeD5OriginalEndCechAllTupleSlots K T 0) :
    nativeD5OriginalEndCechAllTupleDifferential K T 1
      (nativeD5OriginalEndCechAllTupleDifferential K T 0 b) = 0 := by
  funext t
  let A := E.val.obj (op (nativeD5OriginalCechTupleOpen K t))
  letI : AddCommGroup (A : Type u) := inferInstance
  let c := nativeD5OriginalEndCechAllTupleDifferential K T 0 b
  let read (j : Fin 3) : A :=
    E.val.map (nativeD5OriginalCechAllTupleDrop K t j).op (c (t ∘ j.succAbove))
  let y (j : Fin 3) (k : Fin 2) : A :=
    E.val.map (nativeD5OriginalCechDoubleLegZero K t j k).op
      (b (nativeD5OriginalCechDoubleDropZero t j k))
  have hread (j : Fin 3) : read j = y j 0 - y j 1 := by
    let f := E.val.map (nativeD5OriginalCechAllTupleDrop K t j).op
    let x (k : Fin 2) : chartSections (nativeD5OriginalCechTupleOpen K (t ∘ j.succAbove)) E :=
      E.val.map (nativeD5OriginalCechAllTupleDrop K (t ∘ j.succAbove) k).op
        (b (nativeD5OriginalCechDoubleDropZero t j k))
    calc
      read j = f (x 0 - x 1) :=
        congrArg (fun z : chartSections (nativeD5OriginalCechTupleOpen K (t ∘ j.succAbove)) E => f z)
          (nativeD5OriginalEndCechAllTupleDifferential_zeroAt K T b (t ∘ j.succAbove))
      _ = f (x 0) - f (x 1) := f.hom.map_sub _ _
      _ = _ := congrArg₂ (· - ·) (nativeD5OriginalCechDoubleLegZero_read K T b t j 0)
        (nativeD5OriginalCechDoubleLegZero_read K T b t j 1)
  have h0 : y 0 0 = y 1 0 :=
    nativeD5OriginalCechDoubleLegZero_congr K T b t 0 1 0 0 (nativeD5OriginalCechDoubleDropZero_last t)
  have h1 : y 0 1 = y 2 0 :=
    nativeD5OriginalCechDoubleLegZero_congr K T b t 0 2 1 0 (nativeD5OriginalCechDoubleDropZero_middle t)
  have h2 : y 1 1 = y 2 1 :=
    nativeD5OriginalCechDoubleLegZero_congr K T b t 1 2 1 1 (nativeD5OriginalCechDoubleDropZero_first t)
  change nativeD5OriginalEndCechAllTupleDifferential K T 1 c t = (0 : A)
  calc
    _ = read 0 - read 1 + read 2 := nativeD5OriginalEndCechAllTupleDifferential_oneAt K T c t
    _ = (y 0 0 - y 0 1) - (y 1 0 - y 1 1) + (y 2 0 - y 2 1) := by rw [hread 0, hread 1, hread 2]
    _ = 0 := by
      rw [h0, h1, h2]
      abel

#print axioms nativeD5OriginalEndCechAllTupleDifferential_square_zero
end HigherReconstruction.D5ActualAffine
end
