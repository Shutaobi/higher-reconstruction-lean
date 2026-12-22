import D5ActualOriginalOldSameUEndPointCoconeAugmentation
import D5ActualOriginalCechAllTupleLowDegreeSignedValue

/-! The same old U on the literal all-tuple cover. Reading its actual
degree-one differential into the point product through the additive
stalk cocone gives the original three signed coordinate reads, also
on repeated tuples. A closed source cocycle therefore has zero
signed point read in the target. This is not positive acyclicity. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

private abbrev sameUPointTupleBundle : (literalSixChartScheme K).Modules :=
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U

private abbrev sameUPointTupleEnd : (literalSixChartScheme K).Modules :=
  nativeActualMeetEndModuleSheaf (sameUPointTupleBundle K U)

variable {I : NativeActualSchemeStalkModuleFamily (literalSixChartScheme K)}
variable (f : sameUPointTupleEnd K U ⟶ nativeActualSchemeStalkPointProductSheaf I)

def nativeD5OriginalOldSameUEnd_pointTupleRead {n : ℕ} (t : Fin (n + 1) → Fin 6)
    {x : literalSixChartScheme K} (hx : x ∈ nativeD5OriginalCechTupleOpen K t)
    (z : chartSections (nativeD5OriginalCechTupleOpen K t) (sameUPointTupleEnd K U)) : I x :=
  nativeActualSchemeStalkPointProductEvalAddMap f x
    (TopCat.Presheaf.germ (sameUPointTupleEnd K U).val.presheaf
      (nativeD5OriginalCechTupleOpen K t) x hx z)

theorem nativeD5OriginalOldSameUEnd_pointTupleRead_firstDifferential
    (c : NativeD5OriginalEndCechAllTupleSlots K (sameUPointTupleBundle K U) 1)
    (t : Fin 3 → Fin 6) {x : literalSixChartScheme K} (hx : x ∈ nativeD5OriginalCechTupleOpen K t) :
    let read (j : Fin 3) := nativeD5OriginalOldSameUEnd_pointTupleRead K U f
      (t ∘ j.succAbove) (leOfHom (nativeD5OriginalCechAllTupleDrop K t j) hx) (c (t ∘ j.succAbove))
    nativeD5OriginalOldSameUEnd_pointTupleRead K U f t hx
      (nativeD5OriginalEndCechAllTupleDifferential K (sameUPointTupleBundle K U) 1 c t) =
      read 0 - read 1 + read 2 := by
  let T := sameUPointTupleBundle K U
  let E := sameUPointTupleEnd K U
  let A := E.val.obj (op (nativeD5OriginalCechTupleOpen K t))
  letI : AddCommGroup (A : Type u) := inferInstance
  let e : (A : Type u) →+ I x := nativeActualSchemeStalkPointProductEval f hx
  let y (j : Fin 3) : A := E.val.map (nativeD5OriginalCechAllTupleDrop K t j).op (c (t ∘ j.succAbove))
  let read (j : Fin 3) := nativeD5OriginalOldSameUEnd_pointTupleRead K U f
    (t ∘ j.succAbove) (leOfHom (nativeD5OriginalCechAllTupleDrop K t j) hx) (c (t ∘ j.succAbove))
  have hr (j : Fin 3) : e (y j) = read j := by
    let k := nativeD5OriginalCechAllTupleDrop K t j
    let v := c (t ∘ j.succAbove)
    exact (nativeActualSchemeStalkPointProductEval_restrict f k hx v).trans
      (nativeActualSchemeStalkPointProductEvalAddMap_germ f (leOfHom k hx) v).symm
  change nativeD5OriginalOldSameUEnd_pointTupleRead K U f t hx
    (nativeD5OriginalEndCechAllTupleDifferential K T 1 c t) = read 0 - read 1 + read 2
  calc
    _ = e (nativeD5OriginalEndCechAllTupleDifferential K T 1 c t) :=
      nativeActualSchemeStalkPointProductEvalAddMap_germ f hx _
    _ = e (y 0 - y 1 + y 2) := congrArg (fun z : A => e z)
      (nativeD5OriginalEndCechAllTupleDifferential_oneAt K T c t)
    _ = _ := by simp only [map_add, map_sub, hr]

theorem nativeD5OriginalOldSameUEnd_pointTupleRead_closedTriple
    (c : NativeD5OriginalEndCechAllTupleSlots K (sameUPointTupleBundle K U) 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K (sameUPointTupleBundle K U) 1 c = 0)
    (t : Fin 3 → Fin 6) {x : literalSixChartScheme K} (hx : x ∈ nativeD5OriginalCechTupleOpen K t) :
    let read (j : Fin 3) := nativeD5OriginalOldSameUEnd_pointTupleRead K U f
      (t ∘ j.succAbove) (leOfHom (nativeD5OriginalCechAllTupleDrop K t j) hx) (c (t ∘ j.succAbove))
    read 0 - read 1 + read 2 = 0 := by
  have hh := nativeD5OriginalOldSameUEnd_pointTupleRead_firstDifferential K U f c t hx
  rw [hc] at hh
  refine hh.symm.trans ?_
  unfold nativeD5OriginalOldSameUEnd_pointTupleRead
  simp only [Pi.zero_apply, map_zero]

#print axioms nativeD5OriginalOldSameUEnd_pointTupleRead
#print axioms nativeD5OriginalOldSameUEnd_pointTupleRead_firstDifferential
#print axioms nativeD5OriginalOldSameUEnd_pointTupleRead_closedTriple
end HigherReconstruction.D5ActualAffine
end
