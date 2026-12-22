import D5ActualOriginalCechPointAnchor
import D5ActualOriginalCechStacksAllTupleDrop
import D5ActualSchemeStalkPointProductSheaf

/-! The horizontal insertion map on sections of the genuine
point-product sheaf over the original Fin 6 tuple opens. The
anchor varies with the point, so this is not the local fixed-open
contracting homotopy for an arbitrary coefficient sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (I : NativeActualSchemeStalkModuleFamily (literalSixChartScheme K))

abbrev NativeD5OriginalCechPointProductSlots (n : ℕ) :=
  ∀ t : Fin (n+1) → Fin 6,
    chartSections (nativeD5OriginalCechTupleOpen K t) (nativeActualSchemeStalkPointProductSheaf I)

def nativeD5OriginalCechPointProductRead {n : ℕ}
    (c : NativeD5OriginalCechPointProductSlots K I n) (t : Fin (n+1) → Fin 6)
    {x : literalSixChartScheme K} (hx : x ∈ nativeD5OriginalCechTupleOpen K t) : I x :=
  (c t : NativeActualSchemePointProductSections (nativeActualSchemeStalkPointGroups I)
    (nativeD5OriginalCechTupleOpen K t)) ⟨x, hx⟩

def nativeD5OriginalCechPointProductH (n : ℕ) (c : NativeD5OriginalCechPointProductSlots K I (n+1)) :
    NativeD5OriginalCechPointProductSlots K I n := fun t x =>
  nativeD5OriginalCechPointProductRead K I c (Fin.cons (nativeD5OriginalCechPointAnchor K x.val) t)
    (nativeD5OriginalCechPointAnchor_prepend_mem K t x.val x.property)

theorem nativeD5OriginalCechPointProductH_read (n : ℕ)
    (c : NativeD5OriginalCechPointProductSlots K I (n+1)) (t : Fin (n+1) → Fin 6)
    {x : literalSixChartScheme K} (hx : x ∈ nativeD5OriginalCechTupleOpen K t) :
    nativeD5OriginalCechPointProductRead K I (nativeD5OriginalCechPointProductH K I n c) t hx =
      nativeD5OriginalCechPointProductRead K I c (Fin.cons (nativeD5OriginalCechPointAnchor K x) t)
        (nativeD5OriginalCechPointAnchor_prepend_mem K t x hx) :=
  rfl

omit [Field K] [CharZero K] in
theorem nativeD5OriginalCechTuplePrepend_drop_zero {n : ℕ} (a : Fin 6) (t : Fin (n+1) → Fin 6) :
    (Fin.cons a t) ∘ (0 : Fin (n+2)).succAbove = t := by
  funext j
  simp only [Function.comp_apply, Fin.zero_succAbove, Fin.cons_succ]

omit [Field K] [CharZero K] in
theorem nativeD5OriginalCechTuplePrepend_drop_succ {n : ℕ} (a : Fin 6)
    (t : Fin (n+2) → Fin 6) (j : Fin (n+2)) :
    (Fin.cons a t) ∘ j.succ.succAbove = Fin.cons a (t ∘ j.succAbove) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [Function.comp_apply, Fin.succ_succAbove_zero, Fin.cons_zero]
  · simp only [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]

#print axioms nativeD5OriginalCechPointProductRead
#print axioms nativeD5OriginalCechPointProductH
#print axioms nativeD5OriginalCechPointProductH_read
#print axioms nativeD5OriginalCechTuplePrepend_drop_zero
#print axioms nativeD5OriginalCechTuplePrepend_drop_succ
end HigherReconstruction.D5ActualAffine
end
