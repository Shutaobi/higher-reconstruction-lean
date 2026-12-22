import D5ActualContractionGammaHomNaturality
import D5ActualSectionsEndFaceComposition
import D5ActualStructureModuleFiniteProjective

/-! # The actual canonical trivialization over a fixed contraction

Here the canonical sheaf and its global trivialization are the supplied
geometric conclusion. The base acts through the real contraction on
each open. The maps constructed below use actual sheaf evaluation
and restriction; no independent choice of local frames is required. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)

def nativeSameFSectionsModule (U : X.Opens) (T : X.Modules) :
    Module R (chartSections U T) :=
  Module.compHom (chartSections U T) (nativeActualOpenBaseScalar (nativeActualContractionGammaHom f) U)

def nativeSameFSectionsRestriction (U W : X.Opens) (h : W ≤ U) (T : X.Modules) :
    letI : Module R (chartSections U T) := nativeSameFSectionsModule f U T
    letI : Module R (chartSections W T) := nativeSameFSectionsModule f W T
    chartSections U T →ₗ[R] chartSections W T := by
  letI : Module R (chartSections U T) := nativeSameFSectionsModule f U T
  letI : Module R (chartSections W T) := nativeSameFSectionsModule f W T
  letI : Module (chartRing U) (chartSections W T) := nativeActualSectionModule U W h T
  let r : chartSections U T →ₗ[chartRing U] chartSections W T :=
    nativeActualSectionsRestriction U W h T
  let a := nativeActualContractionGammaHom f
  let qU : R →+* chartRing U := nativeActualOpenBaseScalar a U
  let qW : R →+* chartRing W := nativeActualOpenBaseScalar a W
  refine { toFun := r, map_add' := r.map_add, map_smul' := ?_ }
  intro b x
  change r (qU b • x) = qW b • r x
  calc
    _ = qU b • r x := r.map_smul _ _
    _ = _ := congrArg (fun c : chartRing W => c • r x)
      (nativeActualOpenBaseScalar_face a U W h b)

theorem nativeSameFSectionsRestriction_apply
    (U W : X.Opens) (h : W ≤ U) (T : X.Modules) (x : chartSections U T) :
    nativeSameFSectionsRestriction f U W h T x = T.val.map (homOfLE h).op x := rfl

variable {L : X.Modules} (e : nativeStructureModule X ≅ L)

def nativeSameFCanonicalFrame (U : X.Opens) :
    letI : Module R (chartSections U L) := nativeSameFSectionsModule f U L
    letI : Module R (chartSections U (nativeStructureModule X)) :=
      nativeSameFSectionsModule f U (nativeStructureModule X)
    chartSections U L ≃ₗ[R] chartSections U (nativeStructureModule X) := by
  letI : Module R (chartSections U L) := nativeSameFSectionsModule f U L
  letI : Module R (chartSections U (nativeStructureModule X)) :=
    nativeSameFSectionsModule f U (nativeStructureModule X)
  let θ := (SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso e.symm
  let invU : chartSections U L →ₗ[chartRing U] chartSections U (nativeStructureModule X) :=
    θ.hom.hom
  let homU : chartSections U (nativeStructureModule X) →ₗ[chartRing U] chartSections U L :=
    θ.inv.hom
  refine { toFun := invU
           invFun := homU
           left_inv := fun x =>
             congrArg (fun k : chartSections U L ⟶ chartSections U L => k x)
               θ.hom_inv_id
           right_inv := fun x =>
             congrArg (fun k : chartSections U (nativeStructureModule X) ⟶
               chartSections U (nativeStructureModule X) => k x) θ.inv_hom_id
           map_add' := invU.map_add
           map_smul' := ?_ }
  intro b x
  let q := nativeActualOpenBaseScalar (nativeActualContractionGammaHom f) U
  change invU (q b • x) = q b • invU x
  exact invU.map_smul (q b) x

theorem nativeSameFCanonicalFrame_apply (U : X.Opens) (x : chartSections U L) :
    nativeSameFCanonicalFrame f e U x = e.inv.val.app (op U) x := rfl

theorem nativeSameFCanonicalFrame_unit (U : X.Opens) :
    nativeSameFCanonicalFrame f e U (e.hom.val.app (op U) (1 : chartRing U)) =
      (show chartSections U (nativeStructureModule X) from (1 : chartRing U)) :=
  (nativeSameFCanonicalFrame f e U).apply_symm_apply
    (show chartSections U (nativeStructureModule X) from (1 : chartRing U))

theorem nativeSameFCanonicalFrame_restrict (U W : X.Opens) (h : W ≤ U) (x : chartSections U L) :
    nativeSameFCanonicalFrame f e W (nativeSameFSectionsRestriction f U W h L x) =
      nativeSameFSectionsRestriction f U W h (nativeStructureModule X)
        (nativeSameFCanonicalFrame f e U x) := by
  change e.inv.val.app (op W) (L.val.map (homOfLE h).op x) =
    (nativeStructureModule X).val.map (homOfLE h).op (e.inv.val.app (op U) x)
  exact PresheafOfModules.naturality_apply e.inv.val (homOfLE h).op x

#print axioms nativeSameFSectionsRestriction_apply
#print axioms nativeSameFCanonicalFrame_unit
#print axioms nativeSameFCanonicalFrame_restrict
end HigherReconstruction.D5ActualAffine
end
