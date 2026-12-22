import D5ActualOriginalCechPointProductH
import D5ActualOriginalOldSameUEndPointTupleTriple

/-! The actual image of the same old-U End cochains into the
point-product sheaf, and its anchored degree-zero section. The
anchor is chosen from the original six chart memberships at the
point, and the value is the previously checked additive stalk read.
No assertion about existence of the point-product presentation is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

abbrev nativeD5OriginalOldSameUPointBundle : (literalSixChartScheme K).Modules :=
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U

abbrev nativeD5OriginalOldSameUPointEnd : (literalSixChartScheme K).Modules :=
  nativeActualMeetEndModuleSheaf (nativeD5OriginalOldSameUPointBundle K U)

variable {I : NativeActualSchemeStalkModuleFamily (literalSixChartScheme K)}
variable (f : nativeD5OriginalOldSameUPointEnd K U ⟶ nativeActualSchemeStalkPointProductSheaf I)

def nativeD5OriginalOldSameUEnd_pointTupleImage (n : ℕ)
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) n) :
    NativeD5OriginalCechPointProductSlots K I n :=
  fun t => f.val.app (op (nativeD5OriginalCechTupleOpen K t)) (c t)

theorem nativeD5OriginalOldSameUEnd_pointTupleImage_reads {n : ℕ}
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) n)
    (t : Fin (n + 1) → Fin 6) {x : literalSixChartScheme K}
    (hx : x ∈ nativeD5OriginalCechTupleOpen K t) :
    nativeD5OriginalCechPointProductRead K I (nativeD5OriginalOldSameUEnd_pointTupleImage K U f n c) t hx =
      nativeD5OriginalOldSameUEnd_pointTupleRead K U f t hx (c t) :=
  (nativeActualSchemeStalkPointProductEvalAddMap_germ f hx (c t)).symm

def nativeD5OriginalOldSameUEnd_pointTuplePrimitive
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1) :
    NativeD5OriginalCechPointProductSlots K I 0 :=
  nativeD5OriginalCechPointProductH K I 0 (nativeD5OriginalOldSameUEnd_pointTupleImage K U f 1 c)

theorem nativeD5OriginalOldSameUEnd_pointTuplePrimitive_reads
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (t : Fin 1 → Fin 6) {x : literalSixChartScheme K} (hx : x ∈ nativeD5OriginalCechTupleOpen K t) :
    let v : Fin (1 + 1) → Fin 6 := Fin.cons (nativeD5OriginalCechPointAnchor K x) t
    let hv : x ∈ nativeD5OriginalCechTupleOpen K (n := 1) v :=
      nativeD5OriginalCechPointAnchor_prepend_mem K (n := 0) t x hx
    nativeD5OriginalCechPointProductRead K I (n := 0)
        (nativeD5OriginalOldSameUEnd_pointTuplePrimitive K U f c) t (x := x) hx =
      nativeD5OriginalOldSameUEnd_pointTupleRead K U f (n := 1) v (x := x) hv (c v) := by
  intro v hv
  have h₁ : nativeD5OriginalCechPointProductRead K I (n := 0)
      (nativeD5OriginalOldSameUEnd_pointTuplePrimitive K U f c) t (x := x) hx =
        nativeD5OriginalCechPointProductRead K I (n := 1)
          (nativeD5OriginalOldSameUEnd_pointTupleImage K U f 1 c) v (x := x) hv :=
    nativeD5OriginalCechPointProductH_read K I 0
      (nativeD5OriginalOldSameUEnd_pointTupleImage K U f 1 c) t (x := x) hx
  exact h₁.trans (nativeD5OriginalOldSameUEnd_pointTupleImage_reads K U f (n := 1) c v (x := x) hv)

#print axioms nativeD5OriginalOldSameUEnd_pointTupleImage
#print axioms nativeD5OriginalOldSameUEnd_pointTupleImage_reads
#print axioms nativeD5OriginalOldSameUEnd_pointTuplePrimitive
#print axioms nativeD5OriginalOldSameUEnd_pointTuplePrimitive_reads
end HigherReconstruction.D5ActualAffine
end
