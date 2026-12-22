import D5ActualOriginalCechAllTupleModuleFiniteFaces
import D5ActualOriginalCechSectionCoefficientMorphism

/-! The passage from literal tuple slots to the original finite row
commutes with the existing coefficient morphism at the identical
window. This is for modules on the literal original scheme; in
particular it applies to the actual End to point-product arrow and
to its first cokernel projection without changing either carrier. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem nativeActualCechFiniteTupleCast_app {X : Scheme.{u}} {M N : X.Modules}
    (q : M ⟶ N) {V W : X.Opens} (h : V = W) (z : chartSections V M) :
    nativeActualCechOpenSectionAddCast N h (q.val.app (op V) z) =
      q.val.app (op W) (nativeActualCechOpenSectionAddCast M h z) := by
  subst W
  rfl

theorem nativeD5OriginalCechAllTupleModuleToFiniteSlots_onMorphism
    {M N : (literalSixChartScheme K).Modules} (q : M ⟶ N) (n : ℕ)
    (b : NativeD5OriginalCechAllTupleModuleSlots K M n) :
    nativeD5OriginalCechAllTupleModuleToFiniteSlots K N n
        (fun t => q.val.app (op (nativeD5OriginalCechTupleOpen K (n := n) t)) (b t)) =
      nativeD5OriginalCechCochainsOnMorphism K q ⊤ n
        (nativeD5OriginalCechAllTupleModuleToFiniteSlots K M n b) := by
  funext s
  let t : Fin (n + 1) → Fin 6 := nativeCechStacksOrderedIndex 6 n s
  let V := nativeD5OriginalCechTupleOpen K (n := n) t
  let W := nativeD5OriginalCechWindow K ⊤ s.val
  let h : V = W := nativeD5OriginalCechTupleOpen_orderedWindow K s
  let x : chartSections V M := b t
  let y : chartSections (⊤ : (literalSixChartScheme K).Opens)
      (nativeD5OriginalCechCoefficientSheaf K M s.val) :=
    nativeD5OriginalCechAllTupleModuleToFiniteSlots K M n b s
  change (nativeActualCechOpenSectionAddCast N h (q.val.app (op V) x) : chartSections W N) =
    (nativeD5OriginalCechCoefficientOnMorphism K q ⊤ s.val y : chartSections W N)
  calc
    _ = q.val.app (op W) (nativeActualCechOpenSectionAddCast M h x) :=
      nativeActualCechFiniteTupleCast_app q h x
    _ = _ := (nativeD5OriginalCechCoefficientOnMorphism_read K q ⊤ s.val y).symm

#print axioms nativeD5OriginalCechAllTupleModuleToFiniteSlots_onMorphism
end HigherReconstruction.D5ActualAffine
end
