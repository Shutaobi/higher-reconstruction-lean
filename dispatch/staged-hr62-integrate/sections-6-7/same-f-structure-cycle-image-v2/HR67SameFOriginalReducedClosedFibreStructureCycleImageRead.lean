import HigherReconstruction.HR67SameFOriginalReducedClosedFibreCechDeltaOneOnImages

/-! A low-degree consumer for the literal O_H: a representative in the
existing degree-one kernel has zero signed face residual on the actual
triple image. No cycle quotient or cohomology object is redefined. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

/-- The definitional equality transport used by the upstream image
read. This is not a second chart equivalence. -/
private def nativeSameFStructureCycleOpenTransport {H : Scheme.{u}} {A B : H.Opens}
    (M : H.Modules) (e : A = B) :
    chartSections A M ≃+ chartSections B M := by
  cases e
  exact AddEquiv.refl _

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X)) (hab : a < b) (hbc : b < c)

theorem nativeSameFOriginalReducedClosedFibreStructureCycleImage_read :
    let H := nativeSameFOriginalReducedClosedFibreGlued f
    let U := nativeSameFOriginalReducedClosedFibreCechOpen f
    let ρ := nativeSameFOriginalReducedClosedFibreGluedToResidue f
    let M := nativeStructureModule H
    letI : ∀ s, Module (NativeSameFClosedResidueRing R) (NativeSameFSectionSlot U M s) :=
      nativeSameFSectionSlotModule ρ U M
    let D := nativeSameFCechSectionRestrictions ρ U M
    ∀ z : LinearMap.ker (delta D.asStrict.edges 1),
      let q := originalOrderedTripleSlot a b c hab hbc
      let i := originalOrderedTripleFirst a b c hab hbc
      let j := originalOrderedTripleMiddle a b c hab hbc
      let k := originalOrderedTripleLast a b c hab hbc
      let h := nativeSameFOriginalReducedCechErasedDomains f a b c hab hbc
      nativeActualSectionsRestriction _ _ (nativeSameFOriginalReducedCechFace_bc_le f a b c) M
          (nativeSameFStructureCycleOpenTransport M h.1 (z.val (face q i))) -
      nativeActualSectionsRestriction _ _ (nativeSameFOriginalReducedCechFace_ac_le f a b c) M
          (nativeSameFStructureCycleOpenTransport M h.2.1 (z.val (face q j))) +
      nativeActualSectionsRestriction _ _ (nativeSameFOriginalReducedCechFace_ab_le f a b c) M
          (nativeSameFStructureCycleOpenTransport M h.2.2 (z.val (face q k))) = 0 := by
  let H := nativeSameFOriginalReducedClosedFibreGlued f
  let U := nativeSameFOriginalReducedClosedFibreCechOpen f
  let ρ := nativeSameFOriginalReducedClosedFibreGluedToResidue f
  let M := nativeStructureModule H
  letI : ∀ s, Module (NativeSameFClosedResidueRing R) (NativeSameFSectionSlot U M s) :=
    nativeSameFSectionSlotModule ρ U M
  let D := nativeSameFCechSectionRestrictions ρ U M
  refine fun (z : LinearMap.ker (delta D.asStrict.edges 1)) => ?_
  let q := originalOrderedTripleSlot a b c hab hbc
  let i := originalOrderedTripleFirst a b c hab hbc
  let j := originalOrderedTripleMiddle a b c hab hbc
  let k := originalOrderedTripleLast a b c hab hbc
  let h := nativeSameFOriginalReducedCechErasedDomains f a b c hab hbc
  let e := nativeSameFOriginalReducedCechTripleDomain f a b c hab hbc
  let E := nativeSameFStructureCycleOpenTransport M e
  let F₁ := nativeActualSectionsRestriction _ _ (nativeSameFOriginalReducedCechFace_bc_le f a b c) M
    (nativeSameFStructureCycleOpenTransport M h.1 (z.val (face q i)))
  let F₂ := nativeActualSectionsRestriction _ _ (nativeSameFOriginalReducedCechFace_ac_le f a b c) M
    (nativeSameFStructureCycleOpenTransport M h.2.1 (z.val (face q j)))
  let F₃ := nativeActualSectionsRestriction _ _ (nativeSameFOriginalReducedCechFace_ab_le f a b c) M
    (nativeSameFStructureCycleOpenTransport M h.2.2 (z.val (face q k)))
  have hZ : delta D.asStrict.edges 1 z.val = 0 :=
    LinearMap.mem_ker.mp z.property
  have hQ : delta D.asStrict.edges 1 z.val q = 0 :=
    congrArg (fun s : Slots (NativeSameFSectionSlot U M) 2 => s q) hZ
  have read : E (delta D.asStrict.edges 1 z.val q) = F₁ - F₂ + F₃ :=
    nativeSameFOriginalReducedClosedFibreCech_delta₁_onImages f M a b c hab hbc z.val
  change F₁ - F₂ + F₃ = 0
  calc
    _ = E (delta D.asStrict.edges 1 z.val q) := read.symm
    _ = E (0 : NativeSameFSectionSlot U M q.val) :=
      congrArg (fun s : NativeSameFSectionSlot U M q.val => E s) hQ
    _ = 0 := E.map_zero

#print axioms nativeSameFOriginalReducedClosedFibreStructureCycleImage_read
end HigherReconstruction.D5ActualAffine
end
