import HigherReconstruction.HR67OriginalOrderedCechTriple
import HigherReconstruction.HR67SameFCanonicalCechFrame
import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedToOrdinary

/-! Specialize the existing δ₁ to the literal original reduced-fibre
chart opens, the same residue map, and one actual sheaf module.
The three summands are the existing section restrictions on the
three opens obtained by erasure, not newly assigned coefficients. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)

def nativeSameFOriginalReducedClosedFibreCechOpen (i : Fin (nativeSameFFiniteAffineSize X)) :
    (nativeSameFOriginalReducedClosedFibreGlued f).Opens := by
  letI : IsOpenImmersion (nativeSameFOriginalReducedClosedFibreGluedChartIncl f i) :=
    nativeSameFOriginalReducedClosedFibreGluedChartIncl_open f i
  exact (nativeSameFOriginalReducedClosedFibreGluedChartIncl f i).opensRange

variable (M : (nativeSameFOriginalReducedClosedFibreGlued f).Modules)

def nativeSameFOriginalReducedClosedFibreCechThreeFaceRead
    (q : Intersection (nativeSameFFiniteAffineSize X) 2) (i : Face q.val)
    (z : NativeSameFSectionSlot (nativeSameFOriginalReducedClosedFibreCechOpen f) M
      (q.val.erase i.val)) :
    NativeSameFSectionSlot (nativeSameFOriginalReducedClosedFibreCechOpen f) M q.val :=
  nativeActualSectionsRestriction
    (nativeAtlasFiniteIntersection (nativeSameFOriginalReducedClosedFibreCechOpen f)
      (q.val.erase i.val))
    (nativeAtlasFiniteIntersection (nativeSameFOriginalReducedClosedFibreCechOpen f) q.val)
    (nativeAtlasFiniteIntersection_subset (nativeSameFOriginalReducedClosedFibreCechOpen f)
      (Finset.erase_subset i.val q.val)) M z

theorem nativeSameFOriginalReducedClosedFibreCech_delta₁_three
    (a b c : Fin (nativeSameFFiniteAffineSize X)) (hab : a < b) (hbc : b < c)
    (x : Slots (NativeSameFSectionSlot (nativeSameFOriginalReducedClosedFibreCechOpen f) M) 1) :
    let U := nativeSameFOriginalReducedClosedFibreCechOpen f
    let ρ := nativeSameFOriginalReducedClosedFibreGluedToResidue f
    letI : ∀ s, Module (NativeSameFClosedResidueRing R) (NativeSameFSectionSlot U M s) :=
      nativeSameFSectionSlotModule ρ U M
    let q := originalOrderedTripleSlot a b c hab hbc
    let i := originalOrderedTripleFirst a b c hab hbc
    let j := originalOrderedTripleMiddle a b c hab hbc
    let k := originalOrderedTripleLast a b c hab hbc
    delta (nativeSameFCechSectionRestrictions ρ U M).asStrict.edges 1 x q =
      nativeSameFOriginalReducedClosedFibreCechThreeFaceRead f M q i (x (face q i)) -
        nativeSameFOriginalReducedClosedFibreCechThreeFaceRead f M q j (x (face q j)) +
          nativeSameFOriginalReducedClosedFibreCechThreeFaceRead f M q k (x (face q k)) := by
  let U := nativeSameFOriginalReducedClosedFibreCechOpen f
  let ρ := nativeSameFOriginalReducedClosedFibreGluedToResidue f
  letI : ∀ s, Module (NativeSameFClosedResidueRing R) (NativeSameFSectionSlot U M s) :=
    nativeSameFSectionSlotModule ρ U M
  let q := originalOrderedTripleSlot a b c hab hbc
  let i := originalOrderedTripleFirst a b c hab hbc
  let j := originalOrderedTripleMiddle a b c hab hbc
  let k := originalOrderedTripleLast a b c hab hbc
  let D := nativeSameFCechSectionRestrictions ρ U M
  have read (t : Face q.val) :
      D.asStrict.edges q.val t (x (face q t)) =
        nativeSameFOriginalReducedClosedFibreCechThreeFaceRead f M q t (x (face q t)) :=
    D.original_delta_only_nonempty 1 x q t
  change delta D.asStrict.edges 1 x q = _
  calc
    _ = D.asStrict.edges q.val i (x (face q i)) - D.asStrict.edges q.val j (x (face q j)) +
        D.asStrict.edges q.val k (x (face q k)) :=
      originalOrderedTriple_delta₁ a b c hab hbc D.asStrict.edges x
    _ = _ := by rw [read i, read j, read k]

#print axioms nativeSameFOriginalReducedClosedFibreCech_delta₁_three
end HigherReconstruction.D5ActualAffine
end
