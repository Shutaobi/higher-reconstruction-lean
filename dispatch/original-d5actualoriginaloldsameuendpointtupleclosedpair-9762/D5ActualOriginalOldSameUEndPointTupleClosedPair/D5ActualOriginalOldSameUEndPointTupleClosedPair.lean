import D5ActualOriginalOldSameUEndPointTuplePrimitive
import Mathlib.Tactic.Abel

/-! The pointwise degree-one identity on the true original pair
windows. On the prepended triple (a(x),i,j), the three faces are
(i,j), (a(x),j), (a(x),i). Thus the actual chosen primitive reads
c(i,j) as b(j)-b(i), including repeated tuples. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {I : NativeActualSchemeStalkModuleFamily (literalSixChartScheme K)}
variable (f : nativeD5OriginalOldSameUPointEnd K U ⟶ nativeActualSchemeStalkPointProductSheaf I)

private theorem sameUPointRead_renamePair
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    {s t : Fin 2 → Fin 6} (e : s = t) {x : literalSixChartScheme K}
    (hs : x ∈ nativeD5OriginalCechTupleOpen K s) (ht : x ∈ nativeD5OriginalCechTupleOpen K t) :
    nativeD5OriginalOldSameUEnd_pointTupleRead K U f s hs (c s) =
      nativeD5OriginalOldSameUEnd_pointTupleRead K U f t ht (c t) := by
  subst t
  rfl

theorem nativeD5OriginalOldSameUEnd_pointTuplePrimitive_closedPair
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0)
    (t : Fin 2 → Fin 6) {x : literalSixChartScheme K} (hx : x ∈ nativeD5OriginalCechTupleOpen K t) :
    let b := nativeD5OriginalOldSameUEnd_pointTuplePrimitive K U f c
    let y (j : Fin 2) := nativeD5OriginalCechPointProductRead K I b
      (t ∘ j.succAbove) (leOfHom (nativeD5OriginalCechAllTupleDrop K t j) hx)
    y 0 - y 1 =
      nativeD5OriginalCechPointProductRead K I (nativeD5OriginalOldSameUEnd_pointTupleImage K U f 1 c) t hx := by
  let a := nativeD5OriginalCechPointAnchor K x
  let v : Fin 3 → Fin 6 := Fin.cons a t
  let hv := nativeD5OriginalCechPointAnchor_prepend_mem K t x hx
  let b := nativeD5OriginalOldSameUEnd_pointTuplePrimitive K U f c
  let y (j : Fin 2) := nativeD5OriginalCechPointProductRead K I b
    (t ∘ j.succAbove) (leOfHom (nativeD5OriginalCechAllTupleDrop K t j) hx)
  let z := nativeD5OriginalCechPointProductRead K I
    (nativeD5OriginalOldSameUEnd_pointTupleImage K U f 1 c) t hx
  let read (j : Fin 3) := nativeD5OriginalOldSameUEnd_pointTupleRead K U f
    (v ∘ j.succAbove) (leOfHom (nativeD5OriginalCechAllTupleDrop K v j) hv) (c (v ∘ j.succAbove))
  have h := nativeD5OriginalOldSameUEnd_pointTupleRead_closedTriple K U f c hc v hv
  change read 0 - read 1 + read 2 = 0 at h
  have hzero : read 0 = z :=
    (sameUPointRead_renamePair K U f c (nativeD5OriginalCechTuplePrepend_drop_zero a t)
      (leOfHom (nativeD5OriginalCechAllTupleDrop K v (0 : Fin 3)) hv) hx).trans
      (nativeD5OriginalOldSameUEnd_pointTupleImage_reads K U f c t hx).symm
  have hsucc (j : Fin 2) : read j.succ = y j := by
    let ht := leOfHom (nativeD5OriginalCechAllTupleDrop K t j) hx
    let hh := nativeD5OriginalCechPointAnchor_prepend_mem K (t ∘ j.succAbove) x ht
    exact (sameUPointRead_renamePair K U f c (nativeD5OriginalCechTuplePrepend_drop_succ a t j)
      (leOfHom (nativeD5OriginalCechAllTupleDrop K v j.succ) hv) hh).trans
      (nativeD5OriginalOldSameUEnd_pointTuplePrimitive_reads K U f c (t ∘ j.succAbove) ht).symm
  have hfirst : read 1 = y 0 := hsucc 0
  have hsecond : read 2 = y 1 := hsucc 1
  rw [hzero, hfirst, hsecond] at h
  change y 0 - y 1 = z
  calc
    _ = z - (z - y 0 + y 1) := by abel
    _ = _ := by rw [h, sub_zero]

#print axioms nativeD5OriginalOldSameUEnd_pointTuplePrimitive_closedPair
end HigherReconstruction.D5ActualAffine
end
