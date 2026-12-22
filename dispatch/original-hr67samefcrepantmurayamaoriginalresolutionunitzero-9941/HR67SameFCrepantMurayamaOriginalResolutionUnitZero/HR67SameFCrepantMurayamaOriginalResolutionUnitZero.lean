import HigherReconstruction.HR67SameFActualModuleDirectImageFunctor
import HigherReconstruction.HR67SameFCrepantMurayamaFrameIso
import HigherReconstruction.HR67SameFOriginalJEAugmentCoverUnit

/-! The degree-zero face of the marked comparison on the original finite
cover. For the first arrow i₀ of the chosen resolution, restrict the
actual O_B → f_*O_X → f_*I⁰ to this cover. This is exactly the result of
applying i₀ on each singleton to the very unit in 9115. The assertion is
an ordinary naturality identity for that arrow; it does not assume a
resolution theorem, construct Rf_*, or assert positive cohomology. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite NativeActualRelativeSectionUnit
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {m : ℕ}
  (f : X ⟶ Spec R) (U : Fin m → X.Opens)
  {omegaB : (Spec R).Modules} {P omegaX : X.Modules}
  (eB : nativeStructureModule (Spec R) ≅ omegaB)
  (eta : NativeActualRelativeSectionUnit f omegaB P)
  (hEta : eta.IsCanonicalPullbackUnit) (nu : P ≅ omegaX)

theorem nativeSameFCrepantMurayamaOriginalCover_resolutionUnit_zero
    (cover : (⨆ i, U i) = ⊤) {I₀ : X.Modules}
    (i₀ : nativeStructureModule X ⟶ I₀) (r : R) :
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    letI : ∀ s, Module R (NativeSameFSectionSlot U omegaX s) :=
      nativeSameFSectionSlotModule f U omegaX
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    let F := nativeSameFActualModuleDirectImageFunctor f
    let u := (nativeActualRelativeStructureUnit f).toDirectImageHom ≫ F.map i₀
    nativeSameFCechGlobalRestriction f U I₀
        ((u.val.app (op (⊤ : (Spec R).Opens))).hom ((Scheme.ΓSpecIso R).inv.hom r)) =
      fun s : Intersection m 0 =>
        (i₀.val.app (op (nativeActualCechZeroOpen U s))).hom
          ((nativeSameFOriginalJEAugmentCover f U
            (nativeSameFCrepantMurayamaFrameIso f eB eta hEta nu) cover).unitSection r s) := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U omegaX s) :=
    nativeSameFSectionSlotModule f U omegaX
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let O := nativeStructureModule X
  let e := nativeSameFCrepantMurayamaFrameIso f eB eta hEta nu
  let F := nativeSameFActualModuleDirectImageFunctor f
  let W : (Spec R).Opens := ⊤
  let u : nativeStructureModule (Spec R) ⟶ F.obj I₀ :=
    (nativeActualRelativeStructureUnit f).toDirectImageHom ≫ F.map i₀
  let z : chartSections (⊤ : X.Opens) I₀ :=
    (u.val.app (op W)).hom ((Scheme.ΓSpecIso R).inv.hom r)
  let a : chartSections (⊤ : X.Opens) O := nativeActualContractionGammaHom f r
  have hz : z = (i₀.val.app (op (⊤ : X.Opens))).hom a := by
    change (((F.map i₀).val.app (op W)).hom a) = (i₀.val.app (op (⊤ : X.Opens))).hom a
    exact nativeSameFActualModuleDirectImageFunctor_map_app f i₀ W a
  have ha : (nativeSameFOriginalJEAugmentCover f U e cover).unitSection r =
      nativeSameFCechGlobalRestriction f U O a :=
    (nativeSameFOriginalJEAugmentCover_unit_apply f U e cover r).trans
      (nativeSameFStructureCechBaseAugmentation_factor f U r)
  change nativeSameFCechGlobalRestriction f U I₀ z = _
  funext s
  let V := nativeActualCechZeroOpen U s
  let h : V ≤ (⊤ : X.Opens) := le_top
  let v : chartSections V O →ₗ[chartRing V] chartSections V I₀ := (i₀.val.app (op V)).hom
  have hn :
      nativeActualSectionsRestriction ⊤ V h I₀ ((i₀.val.app (op (⊤ : X.Opens))).hom a) =
        v (nativeActualSectionsRestriction ⊤ V h O a) := by
    change I₀.val.map (homOfLE h).op ((i₀.val.app (op (⊤ : X.Opens))).hom a) =
      (i₀.val.app (op V)).hom (O.val.map (homOfLE h).op a)
    exact (PresheafOfModules.naturality_apply i₀.val (homOfLE h).op a).symm
  calc
    _ = nativeActualSectionsRestriction ⊤ V h I₀ z :=
      nativeSameFCechGlobalRestriction_apply f U I₀ z s
    _ = nativeActualSectionsRestriction ⊤ V h I₀ ((i₀.val.app (op (⊤ : X.Opens))).hom a) :=
      congrArg (fun b : chartSections (⊤ : X.Opens) I₀ =>
        nativeActualSectionsRestriction ⊤ V h I₀ b) hz
    _ = v (nativeActualSectionsRestriction ⊤ V h O a) := hn
    _ = v (nativeSameFCechGlobalRestriction f U O a s) :=
      congrArg (fun b : chartSections V O => v b)
        (nativeSameFCechGlobalRestriction_apply f U O a s).symm
    _ = _ := congrArg (fun b : chartSections V O => v b) (congrFun ha s).symm

#print axioms nativeSameFCrepantMurayamaOriginalCover_resolutionUnit_zero
end HigherReconstruction.D5ActualAffine
end
