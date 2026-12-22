import HigherReconstruction.HR67SameFFiniteAffineCechCover
import HigherReconstruction.HR67SameFOriginalCoverGammaRestriction
import HR67SameFStructureCechBaseAugmentation

/-! The degree-zero comparison on the actual finite affine cover of the
same source X. The map is the original global restriction into the
kernel of the original signed δ₀, and the map out of R is the original
base augmentation. This is ordinary H⁰, not a positive or derived
comparison, and does not involve the quotient of a tilting summand. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}
  (f : X ⟶ Spec R)

def nativeSameFFiniteStructureCechHZeroEquiv :
    let U := nativeSameFFiniteAffineOpen X
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    let D := nativeSameFCechSectionRestrictions f U (nativeStructureModule X)
    NativeSameFGlobalSectionRing X ≃ₗ[R] LinearMap.ker (delta D.asStrict.edges 0) := by
  let U := nativeSameFFiniteAffineOpen X
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let D := nativeSameFCechSectionRestrictions f U (nativeStructureModule X)
  let δ := delta D.asStrict.edges 0
  let a := nativeSameFOriginalCoverJ f U
  have ha : Function.Injective a ∧ Function.Exact a δ :=
    nativeSameFOriginalCoverJ_exact f U (nativeSameFFiniteAffineOpen_iSup X)
  let j : NativeSameFGlobalSectionRing X →ₗ[R] LinearMap.ker δ :=
    a.codRestrict _ (fun x => LinearMap.mem_ker.mpr ((ha.2 (a x)).mpr ⟨x, rfl⟩))
  change NativeSameFGlobalSectionRing X ≃ₗ[R] LinearMap.ker δ
  refine LinearEquiv.ofBijective j ⟨?_, ?_⟩
  · intro x y h
    apply ha.1
    exact congrArg (fun z : LinearMap.ker δ => z.val) h
  · intro z
    obtain ⟨x, hx⟩ := (ha.2 z.val).mp (LinearMap.mem_ker.mp z.property)
    exact ⟨x, Subtype.ext hx⟩

theorem nativeSameFFiniteStructureCechHZeroEquiv_apply (x : NativeSameFGlobalSectionRing X) :
    let U := nativeSameFFiniteAffineOpen X
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    (nativeSameFFiniteStructureCechHZeroEquiv f x).val = nativeSameFOriginalCoverJ f U x :=
  rfl

theorem nativeSameFFiniteStructureCechHZeroEquiv_base_apply (r : R) :
    let U := nativeSameFFiniteAffineOpen X
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    (nativeSameFFiniteStructureCechHZeroEquiv f (nativeActualContractionGammaHom f r)).val =
      nativeSameFStructureCechBaseAugmentation f U r := by
  let U := nativeSameFFiniteAffineOpen X
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let g := nativeActualContractionGammaHom f
  change (nativeSameFFiniteStructureCechHZeroEquiv f (g r)).val =
    nativeSameFStructureCechBaseAugmentation f U r
  calc
    _ = nativeSameFOriginalCoverJ f U (g r) :=
      nativeSameFFiniteStructureCechHZeroEquiv_apply f (g r)
    _ = nativeSameFCechGlobalRestriction f U (nativeStructureModule X) (g r) :=
      nativeSameFOriginalCoverJ_apply f U (g r)
    _ = _ := (nativeSameFStructureCechBaseAugmentation_factor f U r).symm

#print axioms nativeSameFFiniteStructureCechHZeroEquiv
#print axioms nativeSameFFiniteStructureCechHZeroEquiv_apply
#print axioms nativeSameFFiniteStructureCechHZeroEquiv_base_apply
end HigherReconstruction.D5ActualAffine
end
