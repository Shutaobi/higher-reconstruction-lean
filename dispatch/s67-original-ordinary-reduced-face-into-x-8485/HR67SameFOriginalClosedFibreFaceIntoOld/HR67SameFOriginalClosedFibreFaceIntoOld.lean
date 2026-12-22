import HigherReconstruction.HR67SameFOriginalOpenSpecGammaInclFace
import HigherReconstruction.HR67SameFReducedClosedFibreFaceRead

/-! The actual ordinary and reduced face arrows land in the same
original scheme through either of the two genuine affine charts.
These are the original-scheme legs used by the native overlap lift. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R A B : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (U W : X.Opens) (h : W ≤ U)

local instance nativeSameFClosedFibreOldFaceChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

abbrev nativeSameFClosedFibreOpenToOld (e : Spec A ≅ (U : Scheme)) :
    Spec (CommRingCat.of (NativeSameFClosedFibreChartRing f U)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U))) ≫
    nativeSameFOpenSpecGammaIncl U e

theorem nativeSameFClosedFibreOpenToOld_face
    (eU : Spec A ≅ (U : Scheme)) (eW : Spec B ≅ (W : Scheme)) :
    Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreFaceRead f U W h)) ≫
        nativeSameFClosedFibreOpenToOld f U eU =
      nativeSameFClosedFibreOpenToOld f W eW := by
  let d : Γ(X, U) ⟶ Γ(X, W) := X.presheaf.map (homOfLE h).op
  let dQ := CommRingCat.ofHom (nativeSameFClosedFibreFaceRead f U W h)
  let qU := CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U))
  let qW := CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W))
  have read : qU ≫ dQ = d ≫ qW :=
    CommRingCat.hom_ext (RingHom.ext fun x => nativeSameFClosedFibreFaceRead_mk f U W h x)
  change Spec.map dQ ≫ (Spec.map qU ≫ nativeSameFOpenSpecGammaIncl U eU) =
    Spec.map qW ≫ nativeSameFOpenSpecGammaIncl W eW
  rw [← Category.assoc, ← Spec.map_comp, read, Spec.map_comp, Category.assoc]
  exact congrArg (fun g : Spec (Γ(X, W)) ⟶ X => Spec.map qW ≫ g)
    (nativeSameFOpenSpecGammaIncl_face U W h eU eW)

theorem nativeSameFReducedClosedFibreOpenToOld_face
    (eU : Spec A ≅ (U : Scheme)) (eW : Spec B ≅ (W : Scheme)) :
    Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f U W h)) ≫
        (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f U)) ≫
          nativeSameFClosedFibreOpenToOld f U eU) =
      Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f W)) ≫
        nativeSameFClosedFibreOpenToOld f W eW := by
  let rU := CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f U)
  let rW := CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f W)
  let dQ := CommRingCat.ofHom (nativeSameFClosedFibreFaceRead f U W h)
  let dR := CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f U W h)
  have hRing : rU ≫ dR = dQ ≫ rW :=
    CommRingCat.hom_ext (nativeSameFReducedClosedFibreFaceRead_reduction_square f U W h)
  have hSpec : Spec.map dR ≫ Spec.map rU = Spec.map rW ≫ Spec.map dQ := by
    rw [← Spec.map_comp, ← Spec.map_comp, hRing]
  change Spec.map dR ≫ (Spec.map rU ≫ nativeSameFClosedFibreOpenToOld f U eU) =
    Spec.map rW ≫ nativeSameFClosedFibreOpenToOld f W eW
  rw [← Category.assoc, hSpec, Category.assoc]
  exact congrArg (fun g : Spec (CommRingCat.of (NativeSameFClosedFibreChartRing f W)) ⟶ X =>
    Spec.map rW ≫ g) (nativeSameFClosedFibreOpenToOld_face f U W h eU eW)

#print axioms nativeSameFClosedFibreOpenToOld_face
#print axioms nativeSameFReducedClosedFibreOpenToOld_face
end HigherReconstruction.D5ActualAffine
end
