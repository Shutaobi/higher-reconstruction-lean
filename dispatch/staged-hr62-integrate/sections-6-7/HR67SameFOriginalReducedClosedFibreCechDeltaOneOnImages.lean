import HigherReconstruction.HR67SameFOriginalReducedClosedFibreCechImageDomains
import HigherReconstruction.HR67SameFOriginalReducedClosedFibreCechFaceImageSquares

/-! The existing degree-one row, evaluated on the literal restriction
of the same M to the open image of the original triple. The argument
moves only along equalities of opens. The three inclusion proofs in
the right-hand side come from the actual bc, ac and ab face morphisms,
in the order and signs of the original differential. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

private def nativeSameFCechSectionOpenCast {H : Scheme.{u}} {A B : H.Opens}
    (M : H.Modules) (e : A = B) :
    chartSections A M ≃+ chartSections B M := by
  cases e
  exact AddEquiv.refl _

private theorem nativeSameFCechSectionRestriction_cast {H : Scheme.{u}}
    {A B A' B' : H.Opens} (M : H.Modules) (eA : A = A') (eB : B = B')
    (h : B ≤ A) (h' : B' ≤ A') (x : chartSections A M) :
    nativeSameFCechSectionOpenCast M eB (nativeActualSectionsRestriction A B h M x) =
      nativeActualSectionsRestriction A' B' h' M (nativeSameFCechSectionOpenCast M eA x) := by
  cases eA
  cases eB
  rfl

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (M : (nativeSameFOriginalReducedClosedFibreGlued f).Modules)
  (a b c : Fin (nativeSameFFiniteAffineSize X)) (hab : a < b) (hbc : b < c)

theorem nativeSameFOriginalReducedClosedFibreCech_delta₁_onImages
    (x : Slots (NativeSameFSectionSlot (nativeSameFOriginalReducedClosedFibreCechOpen f) M) 1) :
    let U := nativeSameFOriginalReducedClosedFibreCechOpen f
    let ρ := nativeSameFOriginalReducedClosedFibreGluedToResidue f
    letI : ∀ s, Module (NativeSameFClosedResidueRing R) (NativeSameFSectionSlot U M s) :=
      nativeSameFSectionSlotModule ρ U M
    let q := originalOrderedTripleSlot a b c hab hbc
    let i := originalOrderedTripleFirst a b c hab hbc
    let j := originalOrderedTripleMiddle a b c hab hbc
    let k := originalOrderedTripleLast a b c hab hbc
    let h := nativeSameFOriginalReducedCechErasedDomains f a b c hab hbc
    let E := nativeSameFCechSectionOpenCast M (nativeSameFOriginalReducedCechTripleDomain f a b c hab hbc)
    E (delta (nativeSameFCechSectionRestrictions ρ U M).asStrict.edges 1 x q) =
      nativeActualSectionsRestriction _ _ (nativeSameFOriginalReducedCechFace_bc_le f a b c) M
          (nativeSameFCechSectionOpenCast M h.1 (x (face q i))) -
      nativeActualSectionsRestriction _ _ (nativeSameFOriginalReducedCechFace_ac_le f a b c) M
          (nativeSameFCechSectionOpenCast M h.2.1 (x (face q j))) +
      nativeActualSectionsRestriction _ _ (nativeSameFOriginalReducedCechFace_ab_le f a b c) M
          (nativeSameFCechSectionOpenCast M h.2.2 (x (face q k))) := by
  let U := nativeSameFOriginalReducedClosedFibreCechOpen f
  let ρ := nativeSameFOriginalReducedClosedFibreGluedToResidue f
  letI : ∀ s, Module (NativeSameFClosedResidueRing R) (NativeSameFSectionSlot U M s) :=
    nativeSameFSectionSlotModule ρ U M
  let q := originalOrderedTripleSlot a b c hab hbc
  let i := originalOrderedTripleFirst a b c hab hbc
  let j := originalOrderedTripleMiddle a b c hab hbc
  let k := originalOrderedTripleLast a b c hab hbc
  let h := nativeSameFOriginalReducedCechErasedDomains f a b c hab hbc
  let e := nativeSameFOriginalReducedCechTripleDomain f a b c hab hbc
  let E := nativeSameFCechSectionOpenCast M e
  let x₁ := x (face q i)
  let x₂ := x (face q j)
  let x₃ := x (face q k)
  let y₁ := nativeSameFOriginalReducedClosedFibreCechThreeFaceRead f M q i x₁
  let y₂ := nativeSameFOriginalReducedClosedFibreCechThreeFaceRead f M q j x₂
  let y₃ := nativeSameFOriginalReducedClosedFibreCechThreeFaceRead f M q k x₃
  have h₁ :
      E y₁ = nativeActualSectionsRestriction _ _ (nativeSameFOriginalReducedCechFace_bc_le f a b c) M
        (nativeSameFCechSectionOpenCast M h.1 x₁) :=
    nativeSameFCechSectionRestriction_cast M h.1 e
      (nativeAtlasFiniteIntersection_subset U (Finset.erase_subset i.val q.val))
      (nativeSameFOriginalReducedCechFace_bc_le f a b c) x₁
  have h₂ :
      E y₂ = nativeActualSectionsRestriction _ _ (nativeSameFOriginalReducedCechFace_ac_le f a b c) M
        (nativeSameFCechSectionOpenCast M h.2.1 x₂) :=
    nativeSameFCechSectionRestriction_cast M h.2.1 e
      (nativeAtlasFiniteIntersection_subset U (Finset.erase_subset j.val q.val))
      (nativeSameFOriginalReducedCechFace_ac_le f a b c) x₂
  have h₃ :
      E y₃ = nativeActualSectionsRestriction _ _ (nativeSameFOriginalReducedCechFace_ab_le f a b c) M
        (nativeSameFCechSectionOpenCast M h.2.2 x₃) :=
    nativeSameFCechSectionRestriction_cast M h.2.2 e
      (nativeAtlasFiniteIntersection_subset U (Finset.erase_subset k.val q.val))
      (nativeSameFOriginalReducedCechFace_ab_le f a b c) x₃
  change E (delta (nativeSameFCechSectionRestrictions ρ U M).asStrict.edges 1 x q) = _
  calc
    _ = E (y₁ - y₂ + y₃) :=
      congrArg (fun z : NativeSameFSectionSlot U M q.val => E z)
        (nativeSameFOriginalReducedClosedFibreCech_delta₁_three f M a b c hab hbc x)
    _ = E y₁ - E y₂ + E y₃ := by rw [map_add, map_sub]
    _ = _ := by rw [h₁, h₂, h₃]

#print axioms nativeSameFOriginalReducedClosedFibreCech_delta₁_onImages
end HigherReconstruction.D5ActualAffine
end
