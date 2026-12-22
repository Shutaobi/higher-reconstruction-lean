import D5ActualOriginalCechAllTupleModuleFiniteFaces
import D5ActualOriginalCechPointProductDifferential
import D5ActualOriginalCechSectionDifferential
import D5ActualOriginalCechStacksOrderedSign

/-! Degree zero of the actual point-product tuple complex projects to the
existing finite-support differential. Each term is the same two-point
face restriction and its original signed position; the sheaf is unchanged. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (I : NativeActualSchemeStalkModuleFamily (literalSixChartScheme K))

theorem nativeD5OriginalCechPointProductFiniteDifferential_zero
    (b : NativeD5OriginalCechPointProductSlots K I 0) :
    let P := nativeActualSchemeStalkPointProductSheaf I
    nativeD5OriginalCechSectionDifferential K P ⊤ 0
        (nativeD5OriginalCechAllTupleModuleToFiniteSlots K P 0 b) =
      nativeD5OriginalCechAllTupleModuleToFiniteSlots K P 1
        (nativeD5OriginalCechPointProductDifferential K I 0 b) := by
  intro P
  funext s
  let t : Fin 2 → Fin 6 := nativeCechStacksOrderedIndex 6 1 s
  let W := nativeD5OriginalCechWindow K ⊤ s.val
  let W' := nativeD5OriginalCechTupleOpen K (n := 1) t
  let A := P.val.obj (op W)
  let B := P.val.obj (op W')
  letI : AddCommGroup (A : Type u) := inferInstance
  letI : AddCommGroup (B : Type u) := inferInstance
  let e : (B : Type u) ≃+ (A : Type u) :=
    nativeActualCechOpenSectionAddCast P (nativeD5OriginalCechTupleOpen_orderedWindow K s)
  let a := nativeD5OriginalCechAllTupleModuleToFiniteSlots K P 0 b
  let l (i : Face s.val) : A := sign s.val i.val •
    P.val.map (nativeD5OriginalCechWindow_restriction K ⊤ (Finset.erase_subset i.val s.val)).op
      (a (face s i))
  let y (j : Fin 2) : B :=
    P.val.map (nativeD5OriginalCechAllTupleDrop K (n := 0) t j).op (b (t ∘ j.succAbove))
  have hf (j : Fin 2) :
      (P.val.map (nativeD5OriginalCechWindow_restriction K ⊤
          (Finset.erase_subset (nativeCechStacksFace s j).val s.val)).op
          (a (face s (nativeCechStacksFace s j))) : A) = e (y j) :=
    nativeD5OriginalCechAllTupleModuleToFiniteSlots_face K P 0 b s j
  change (nativeD5OriginalCechSectionDifferential K P ⊤ 0 a s : A) =
    e (nativeD5OriginalCechPointProductDifferential K I 0 b t)
  calc
    _ = ∑ i : Face s.val, l i :=
      nativeD5OriginalCechSectionDifferential_apply_actualWindow K P ⊤ 0 a s
    _ = ∑ j : Fin 2, l (nativeCechStacksFace s j) :=
      (Equiv.sum_comp (nativeCechStacksFace s).toEquiv l).symm
    _ = ∑ j : Fin 2, e (((-1 : ℤ) ^ (j : ℕ)) • y j) := by
      apply Finset.sum_congr rfl
      intro j _
      change sign s.val (nativeCechStacksFace s j).val •
        (P.val.map (nativeD5OriginalCechWindow_restriction K ⊤
          (Finset.erase_subset (nativeCechStacksFace s j).val s.val)).op
          (a (face s (nativeCechStacksFace s j))) : A) =
        e (((-1 : ℤ) ^ (j : ℕ)) • y j)
      rw [nativeCechStacksOrderedIndex_sign s j, hf j]
      exact (map_zsmul e ((-1 : ℤ) ^ (j : ℕ)) (y j)).symm
    _ = e (∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) • y j) := by rw [map_sum]
    _ = _ := rfl

#print axioms nativeD5OriginalCechPointProductFiniteDifferential_zero
end HigherReconstruction.D5ActualAffine
end
