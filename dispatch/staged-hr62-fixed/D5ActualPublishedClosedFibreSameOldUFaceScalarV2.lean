import D5ActualPublishedClosedFibreSameOldUSectionTensor
import D5ActualAtlasSectionsRestriction

/-! The actual restricting pair of coefficient rings on the same old
and nonreduced fibre windows. The ring square and semilinear module
action are those of the original structure and module sheaves. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {I J : Finset (Option (Fin 5))} (h : I ⊆ J)

def nativeD5OriginalKappaOldWindowRingRestrict :
    NativeD5OriginalKappaOldWindowRing K I →+* NativeD5OriginalKappaOldWindowRing K J :=
  ((independentOldRawScheme K).presheaf.map (homOfLE (actualOldKappaFiniteWindow_le K h)).op).hom

variable (c i : K) (hi : i ^ 2 = -1)

include h in
def nativeD5OriginalKappaFibreWindowRingRestrict :
    NativeD5OriginalKappaFibreWindowRing K c i hi I →+*
      NativeD5OriginalKappaFibreWindowRing K c i hi J :=
  (((fun X : Scheme.{u} => X.presheaf) _).map (homOfLE (actualPublishedKappaFiniteWindow_le K c i hi h)).op).hom

theorem nativeD5OriginalKappaWindowRingRestrict_square
    (a : NativeD5OriginalKappaOldWindowRing K I) :
    (actualKappaOriginalOldWindowScalar K c i hi J).hom
        (nativeD5OriginalKappaOldWindowRingRestrict K h a) =
      nativeD5OriginalKappaFibreWindowRingRestrict K (h := h) c i hi
        ((actualKappaOriginalOldWindowScalar K c i hi I).hom a) :=
  congrArg (fun f : Γ(independentOldRawScheme K, actualOldKappaFiniteWindow K I) ⟶
      Γ(_, publishedClosedFibreFiniteOpen K c i hi J) => f.hom a)
    (actualKappaOriginalOldWindowScalar_restrict K c i hi h)

variable (U : (independentOldRawScheme K).Modules)

def nativeD5OriginalKappaOldWindowModuleRestrict :
    NativeD5OriginalKappaOldWindowUSections K U I →+
      NativeD5OriginalKappaOldWindowUSections K U J :=
  (U.val.map (homOfLE (actualOldKappaFiniteWindow_le K h)).op).hom.toAddMonoidHom

theorem nativeD5OriginalKappaOldWindowModuleRestrict_smul
    (a : NativeD5OriginalKappaOldWindowRing K I)
    (x : NativeD5OriginalKappaOldWindowUSections K U I) :
    nativeD5OriginalKappaOldWindowModuleRestrict K h U (a • x) =
      nativeD5OriginalKappaOldWindowRingRestrict K h a •
        nativeD5OriginalKappaOldWindowModuleRestrict K h U x := by
  let V := actualOldKappaFiniteWindow K I
  let W := actualOldKappaFiniteWindow K J
  let leVW : W ≤ V := actualOldKappaFiniteWindow_le K h
  letI : Module (chartRing V) (chartSections W U) := nativeActualSectionModule V W leVW U
  let r : chartSections V U →ₗ[chartRing V] chartSections W U :=
    nativeActualSectionsRestriction V W leVW U
  exact r.map_smul a x

#print axioms nativeD5OriginalKappaWindowRingRestrict_square
#print axioms nativeD5OriginalKappaOldWindowModuleRestrict_smul
end HigherReconstruction.D5ActualAffine
end
