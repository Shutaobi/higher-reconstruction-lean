import D5ActualOriginalCechStacksAllTupleDrop
import D5ActualOriginalCechStacksSectionOpenCast

/-! Restrict the coefficients on literal tuples to the original finite
support row, on the same native module sheaf. The component at an
increasing tuple is transported only along the already verified
equality of these opens. Each deletion reads the actual finite
support face of the original row. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (M : (literalSixChartScheme K).Modules)

abbrev NativeD5OriginalCechAllTupleModuleSlots (n : ℕ) : Type u :=
  ∀ t : Fin (n + 1) → Fin 6, chartSections (nativeD5OriginalCechTupleOpen K (n := n) t) M

def nativeD5OriginalCechAllTupleModuleToFiniteSlots (n : ℕ)
    (b : NativeD5OriginalCechAllTupleModuleSlots K M n) :
    NativeD5OriginalCechSectionSlots K M ⊤ n :=
  fun s => nativeActualCechOpenSectionAddCast M (nativeD5OriginalCechTupleOpen_orderedWindow K s)
    (b (nativeCechStacksOrderedIndex 6 n s))

theorem nativeD5OriginalCechAllTupleModuleToFiniteSlots_readAt (n : ℕ)
    (b : NativeD5OriginalCechAllTupleModuleSlots K M n) (s : Intersection 6 n)
    (t : Fin (n + 1) → Fin 6)
    (ht : (nativeCechStacksOrderedIndex 6 n s : Fin (n + 1) → Fin 6) = t)
    (hW : nativeD5OriginalCechTupleOpen K (n := n) t = nativeD5OriginalCechWindow K ⊤ s.val) :
    (nativeD5OriginalCechAllTupleModuleToFiniteSlots K M n b s :
        chartSections (nativeD5OriginalCechWindow K ⊤ s.val) M) =
      nativeActualCechOpenSectionAddCast M hW (b t) := by
  subst t
  rfl

theorem nativeD5OriginalCechAllTupleModuleToFiniteSlots_face (n : ℕ)
    (b : NativeD5OriginalCechAllTupleModuleSlots K M n) (s : Intersection 6 (n + 1))
    (j : Fin ((n + 1) + 1)) :
    let t : Fin ((n + 1) + 1) → Fin 6 := nativeCechStacksOrderedIndex 6 (n + 1) s
    let sj := face s (nativeCechStacksFace s j)
    M.val.map (nativeD5OriginalCechWindow_restriction K ⊤
        (Finset.erase_subset (nativeCechStacksFace s j).val s.val)).op
        (nativeD5OriginalCechAllTupleModuleToFiniteSlots K M n b sj) =
      nativeActualCechOpenSectionAddCast M (nativeD5OriginalCechTupleOpen_orderedWindow K s)
        (M.val.map (nativeD5OriginalCechAllTupleDrop K (n := n) t j).op
          (b (t ∘ j.succAbove))) := by
  intro t sj
  let r := nativeD5OriginalCechAllTupleDrop K (n := n) t j
  let r' : nativeD5OriginalCechWindow K ⊤ s.val ⟶ nativeD5OriginalCechWindow K ⊤ sj.val :=
    nativeD5OriginalCechWindow_restriction K ⊤ (Finset.erase_subset (nativeCechStacksFace s j).val s.val)
  have ht : (nativeCechStacksOrderedIndex 6 n sj : Fin (n + 1) → Fin 6) = t ∘ j.succAbove :=
    congrArg (fun e : StacksIncreasingIndex 6 n => (e : Fin (n + 1) → Fin 6))
      (nativeCechStacksOrderedIndex_face s j)
  have hW : nativeD5OriginalCechTupleOpen K (n := n) (t ∘ j.succAbove) =
      nativeD5OriginalCechWindow K ⊤ sj.val :=
    nativeD5OriginalCechTupleOpen_orderedFace K s j
  change M.val.map r'.op (nativeD5OriginalCechAllTupleModuleToFiniteSlots K M n b sj) = _
  calc
    _ = M.val.map r'.op (nativeActualCechOpenSectionAddCast M hW (b (t ∘ j.succAbove))) :=
      congrArg (fun z : chartSections (nativeD5OriginalCechWindow K ⊤ sj.val) M => M.val.map r'.op z)
        (nativeD5OriginalCechAllTupleModuleToFiniteSlots_readAt K M n b sj _ ht hW)
    _ = _ := (nativeActualCechOpenSectionAddCast_restrict M hW
      (nativeD5OriginalCechTupleOpen_orderedWindow K s) r r' (b (t ∘ j.succAbove))).symm

#print axioms nativeD5OriginalCechAllTupleModuleToFiniteSlots
#print axioms nativeD5OriginalCechAllTupleModuleToFiniteSlots_readAt
#print axioms nativeD5OriginalCechAllTupleModuleToFiniteSlots_face
end HigherReconstruction.D5ActualAffine
end
