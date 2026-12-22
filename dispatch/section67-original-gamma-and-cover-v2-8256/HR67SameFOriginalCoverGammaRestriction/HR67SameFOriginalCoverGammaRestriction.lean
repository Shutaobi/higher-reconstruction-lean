import HigherReconstruction.HR67SameFCechZeroGluing
import HigherReconstruction.HR67SameFGenericSectionRead

/-! The old Cover.j with the actual global ring's contraction algebra,
rather than the auxiliary module obtained by restricting scalars along
the identity top-open restriction. The underlying section map is the
already checked native restriction on this f and this U. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {m : ℕ}
  (f : X ⟶ Spec R) (U : Fin m → X.Opens)

def nativeSameFOriginalCoverJ :
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    NativeSameFGlobalSectionRing X →ₗ[R] Slots (NativeSameFSectionSlot U (nativeStructureModule X)) 0 := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let Q := nativeSameFCechGlobalRestriction f U (nativeStructureModule X)
  refine { toFun := fun x => Q x
           map_add' := fun x y => by
             letI : Module R (chartSections (⊤ : X.Opens) (nativeStructureModule X)) :=
               nativeSameFSectionsModule f ⊤ (nativeStructureModule X)
             exact Q.map_add x y
           map_smul' := ?_ }
  intro r x
  let a : R →+* NativeSameFGlobalSectionRing X := nativeActualContractionGammaHom f
  let b : R →+* NativeSameFGlobalSectionRing X :=
    nativeActualOpenBaseScalar a (⊤ : X.Opens)
  change Q (a r * x) = r • Q x
  calc
    _ = Q (b r * x) :=
      congrArg (fun z : NativeSameFGlobalSectionRing X => Q (z * x))
        (nativeSameFGlobalStructureTopScalar f r).symm
    _ = _ := by
      letI : Module R (chartSections (⊤ : X.Opens) (nativeStructureModule X)) :=
        nativeSameFSectionsModule f ⊤ (nativeStructureModule X)
      exact Q.map_smul r x

theorem nativeSameFOriginalCoverJ_apply (x : NativeSameFGlobalSectionRing X) :
    nativeSameFOriginalCoverJ f U x =
      nativeSameFCechGlobalRestriction f U (nativeStructureModule X) x := rfl

theorem nativeSameFOriginalCoverJ_exact (cover : (⨆ i, U i) = ⊤) :
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    Function.Injective (nativeSameFOriginalCoverJ f U) ∧
      Function.Exact (nativeSameFOriginalCoverJ f U)
        (delta (nativeSameFCechSectionRestrictions f U (nativeStructureModule X)).asStrict.edges 0) := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  exact nativeSameFCechGlobalRestriction_exact f U (nativeStructureModule X) cover

#print axioms nativeSameFOriginalCoverJ
#print axioms nativeSameFOriginalCoverJ_apply
#print axioms nativeSameFOriginalCoverJ_exact
end HigherReconstruction.D5ActualAffine
end
