import D5ActualPublishedClosedFibreSameOldUFaceScalar

/-! The identity and composition laws of the actual fibre structure
restrictions and of the sections of the same old U. The equality of
each pair of open arrows is in the original thin open category. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {I J L : Finset (Option (Fin 5))}
variable (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5OriginalKappaFibreWindowRingRestrict_self
    (b : NativeD5OriginalKappaFibreWindowRing K c i hi I) :
    nativeD5OriginalKappaFibreWindowRingRestrict K (show I ⊆ I from by intro a ha; exact ha) c i hi b = b := by
  let X := publishedCompletedFieldFibre K c i hi (residue c)
  let V : X.Opens := publishedClosedFibreFiniteOpen K c i hi I
  let f : op V ⟶ op V :=
    (homOfLE (actualPublishedKappaFiniteWindow_le K c i hi (show I ⊆ I from by intro a ha; exact ha))).op
  have hf : f = 𝟙 (op V) := Subsingleton.elim _ _
  have hm : X.presheaf.map f = 𝟙 (Γ(X, V)) :=
    (congrArg (fun p : op V ⟶ op V => X.presheaf.map p) hf).trans (X.presheaf.map_id (op V))
  exact congrArg (fun p : Γ(X, V) ⟶ Γ(X, V) => p.hom b) hm

theorem nativeD5OriginalKappaFibreWindowRingRestrict_comp (h : I ⊆ J) (k : J ⊆ L)
    (b : NativeD5OriginalKappaFibreWindowRing K c i hi I) :
    nativeD5OriginalKappaFibreWindowRingRestrict K k c i hi
        (nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi b) =
      nativeD5OriginalKappaFibreWindowRingRestrict K (h.trans k) c i hi b := by
  let X := publishedCompletedFieldFibre K c i hi (residue c)
  let V : X.Opens := publishedClosedFibreFiniteOpen K c i hi I
  let W : X.Opens := publishedClosedFibreFiniteOpen K c i hi J
  let Z : X.Opens := publishedClosedFibreFiniteOpen K c i hi L
  let f : op V ⟶ op W := (homOfLE (actualPublishedKappaFiniteWindow_le K c i hi h)).op
  let g : op W ⟶ op Z := (homOfLE (actualPublishedKappaFiniteWindow_le K c i hi k)).op
  let e : op V ⟶ op Z := (homOfLE (actualPublishedKappaFiniteWindow_le K c i hi (h.trans k))).op
  have hfg : f ≫ g = e := Subsingleton.elim _ _
  have hm : X.presheaf.map f ≫ X.presheaf.map g = X.presheaf.map e := by
    rw [← Functor.map_comp, hfg]
  exact congrArg (fun p : Γ(X, V) ⟶ Γ(X, Z) => p.hom b) hm

#print axioms nativeD5OriginalKappaFibreWindowRingRestrict_self
#print axioms nativeD5OriginalKappaFibreWindowRingRestrict_comp
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre

namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {I J L : Finset (Option (Fin 5))}
variable (U : (independentOldRawScheme K).Modules)

theorem nativeD5OriginalKappaOldWindowModuleRestrict_self
    (x : NativeD5OriginalKappaOldWindowUSections K U I) :
    nativeD5OriginalKappaOldWindowModuleRestrict K (show I ⊆ I from by intro a ha; exact ha) U x = x := by
  let V := actualOldKappaFiniteWindow K I
  let f : op V ⟶ op V :=
    (homOfLE (actualOldKappaFiniteWindow_le K (show I ⊆ I from by intro a ha; exact ha))).op
  have hf : f = 𝟙 (op V) := Subsingleton.elim _ _
  have hm : U.val.presheaf.map f = 𝟙 (U.val.presheaf.obj (op V)) :=
    (congrArg (fun p : op V ⟶ op V => U.val.presheaf.map p) hf).trans (U.val.presheaf.map_id (op V))
  exact congrArg (fun p : U.val.presheaf.obj (op V) ⟶ U.val.presheaf.obj (op V) => p x) hm

theorem nativeD5OriginalKappaOldWindowModuleRestrict_comp
    (h : I ⊆ J) (k : J ⊆ L) (x : NativeD5OriginalKappaOldWindowUSections K U I) :
    nativeD5OriginalKappaOldWindowModuleRestrict K k U
        (nativeD5OriginalKappaOldWindowModuleRestrict K h U x) =
      nativeD5OriginalKappaOldWindowModuleRestrict K (h.trans k) U x :=
  (nativeActualSectionsRestriction_comp_apply
    (actualOldKappaFiniteWindow K I) (actualOldKappaFiniteWindow K J)
    (actualOldKappaFiniteWindow K L)
    (actualOldKappaFiniteWindow_le K h) (actualOldKappaFiniteWindow_le K k) U x).symm

#print axioms nativeD5OriginalKappaOldWindowModuleRestrict_self
#print axioms nativeD5OriginalKappaOldWindowModuleRestrict_comp
end HigherReconstruction.D5ActualAffine
end
