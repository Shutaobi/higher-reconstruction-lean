import D5ActualOriginalCechPointProductH

/-! Signed differential of the true point-product terms on the
original all-tuple intersections. In each coordinate each summand
is precisely the same original restriction evaluated at that point. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (I : NativeActualSchemeStalkModuleFamily (literalSixChartScheme K))

def nativeD5OriginalCechPointProductDifferential (n : ℕ)
    (c : NativeD5OriginalCechPointProductSlots K I n) : NativeD5OriginalCechPointProductSlots K I (n+1) :=
  fun t =>
    let P := nativeActualSchemeStalkPointProductSheaf I
    ∑ j : Fin (n+2), (((-1 : ℤ) ^ (j : ℕ)) •
      P.val.map (nativeD5OriginalCechAllTupleDrop K t j).op (c (t ∘ j.succAbove)) :
        chartSections (nativeD5OriginalCechTupleOpen K t) P)

theorem nativeD5OriginalCechPointProductDifferential_read (n : ℕ)
    (c : NativeD5OriginalCechPointProductSlots K I n) (t : Fin (n+2) → Fin 6)
    {x : literalSixChartScheme K} (hx : x ∈ nativeD5OriginalCechTupleOpen K t) :
    nativeD5OriginalCechPointProductRead K I (nativeD5OriginalCechPointProductDifferential K I n c) t hx =
      ∑ j : Fin (n+2), ((-1 : ℤ) ^ (j : ℕ)) •
        nativeD5OriginalCechPointProductRead K I c (t ∘ j.succAbove)
          (leOfHom (nativeD5OriginalCechAllTupleDrop K t j) hx) := by
  let P := nativeActualSchemeStalkPointProductSheaf I
  let A := P.val.obj (op (nativeD5OriginalCechTupleOpen K t))
  let e : (A : Type u) →+ I x :=
    { toFun := fun z => (z : NativeActualSchemePointProductSections (nativeActualSchemeStalkPointGroups I)
        (nativeD5OriginalCechTupleOpen K t)) ⟨x, hx⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  let y (j : Fin (n+2)) : A :=
    P.val.map (nativeD5OriginalCechAllTupleDrop K t j).op (c (t ∘ j.succAbove))
  change e (∑ j : Fin (n+2), ((-1 : ℤ) ^ (j : ℕ)) • y j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact map_zsmul e ((-1 : ℤ) ^ (j : ℕ)) (y j)

theorem nativeD5OriginalCechPointProductRead_rename {n : ℕ}
    (c : NativeD5OriginalCechPointProductSlots K I n) {s t : Fin (n+1) → Fin 6} (e : s = t)
    {x : literalSixChartScheme K} (hs : x ∈ nativeD5OriginalCechTupleOpen K s)
    (ht : x ∈ nativeD5OriginalCechTupleOpen K t) :
    nativeD5OriginalCechPointProductRead K I c s hs = nativeD5OriginalCechPointProductRead K I c t ht := by
  subst t
  rfl

#print axioms nativeD5OriginalCechPointProductDifferential
#print axioms nativeD5OriginalCechPointProductDifferential_read
#print axioms nativeD5OriginalCechPointProductRead_rename
end HigherReconstruction.D5ActualAffine
end
