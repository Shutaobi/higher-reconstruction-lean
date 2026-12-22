import D5ActualOriginalOldSameUEndPointTuplePrimitiveDifferential

/-! The genuine first cokernel of the very same map to the point product.
The primitive's quotient sections agree under each of the actual two
original pair restrictions, including repeats. This is an ordinary
section equality; it does not identify a chosen derived resolution. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {I : NativeActualSchemeStalkModuleFamily (literalSixChartScheme K)}
variable (f : nativeD5OriginalOldSameUPointEnd K U ⟶ nativeActualSchemeStalkPointProductSheaf I)

def nativeD5OriginalOldSameUEnd_pointTuplePrimitive_cokernelSlot
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (t : Fin 1 → Fin 6) : chartSections (nativeD5OriginalCechTupleOpen K (n := 0) t) (cokernel f) :=
  (cokernel.π f).val.app (op (nativeD5OriginalCechTupleOpen K (n := 0) t))
    (nativeD5OriginalOldSameUEnd_pointTuplePrimitive K U f c t)

theorem nativeD5OriginalOldSameUEnd_pointTuplePrimitive_cokernelOverlap
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0)
    (t : Fin 2 → Fin 6) :
    let r (j : Fin 2) : chartSections (nativeD5OriginalCechTupleOpen K (n := 1) t) (cokernel f) :=
      (cokernel f).val.map (nativeD5OriginalCechAllTupleDrop K (n := 0) t j).op
        (nativeD5OriginalOldSameUEnd_pointTuplePrimitive_cokernelSlot K U f c (t ∘ j.succAbove))
    r 0 = r 1 := by
  let W := nativeD5OriginalCechTupleOpen K (n := 1) t
  let P := nativeActualSchemeStalkPointProductSheaf I
  let Q := cokernel f
  let q : P ⟶ Q := cokernel.π f
  let b := nativeD5OriginalOldSameUEnd_pointTuplePrimitive K U f c
  let z : chartSections W (nativeD5OriginalOldSameUPointEnd K U) := c t
  let y (j : Fin 2) : chartSections W P :=
    P.val.map (nativeD5OriginalCechAllTupleDrop K (n := 0) t j).op (b (t ∘ j.succAbove))
  let e : chartSections W P →+ chartSections W Q := (q.val.app (op W)).hom.toAddMonoidHom
  have hySum : (∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) • y j) = f.val.app (op W) z :=
    congrFun (nativeD5OriginalOldSameUEnd_pointTuplePrimitive_differential K U f c hc) t
  have hy : y 0 - y 1 = f.val.app (op W) z := by
    rw [sub_eq_add_neg]
    rw [Fin.sum_univ_two] at hySum
    norm_num [sub_eq_add_neg] at hySum
    exact hySum
  have hz : e (f.val.app (op W) z) = 0 := by
    change q.val.app (op W) (f.val.app (op W) z) = (0 : chartSections W Q)
    calc
      _ = (f ≫ q).val.app (op W) z := rfl
      _ = 0 := by
        rw [show f ≫ q = 0 from cokernel.condition f]
        rfl
  have he : e (y 0) = e (y 1) := by
    apply sub_eq_zero.mp
    rw [← map_sub e, hy, hz]
  have hn (j : Fin 2) : e (y j) =
      Q.val.map (nativeD5OriginalCechAllTupleDrop K (n := 0) t j).op
        (nativeD5OriginalOldSameUEnd_pointTuplePrimitive_cokernelSlot K U f c (t ∘ j.succAbove)) :=
    PresheafOfModules.naturality_apply q.val (nativeD5OriginalCechAllTupleDrop K (n := 0) t j).op
      (b (t ∘ j.succAbove))
  exact (hn 0).symm.trans (he.trans (hn 1))

#print axioms nativeD5OriginalOldSameUEnd_pointTuplePrimitive_cokernelSlot
#print axioms nativeD5OriginalOldSameUEnd_pointTuplePrimitive_cokernelOverlap
end HigherReconstruction.D5ActualAffine
end
