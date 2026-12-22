import HigherReconstruction.HR67SameFOriginalClosedFibreChartCartesian
import HigherReconstruction.HR67SameFOriginalClosedFibreFaceIntoOld

/-! The literal ordinary closed-fibre face is the base change of
the actual affine open restriction. Both vertical paste inputs are
the original single-chart Cartesian squares over the very same
closed point, and the comparison maps read the native quotient
and residue maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} {R A B : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (U W : X.Opens) (h : W ≤ U)

local instance nativeSameFOrdinaryFaceCartesianChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

theorem nativeSameFClosedFibreFace_isPullback_overAffine
    (eU : Spec A ≅ (U : Scheme)) (eW : Spec B ≅ (W : Scheme)) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreFaceRead f U W h)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W))))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U))))
      (Spec.map (X.presheaf.map (homOfLE h).op)) := by
  let m := CommRingCat.ofHom (nativeSameFClosedFibreFaceRead f U W h)
  let ρ := X.presheaf.map (homOfLE h).op
  let qU := CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U))
  let qW := CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W))
  let kU := CommRingCat.ofHom (nativeSameFClosedFibreChartResidueRead f U)
  let kW := CommRingCat.ofHom (nativeSameFClosedFibreChartResidueRead f W)
  let s := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)))
  let jU := nativeSameFOpenSpecGammaIncl U eU
  let jW := nativeSameFOpenSpecGammaIncl W eW
  have quotient : qU ≫ m = ρ ≫ qW :=
    CommRingCat.hom_ext (RingHom.ext fun x => nativeSameFClosedFibreFaceRead_mk f U W h x)
  have residue : kU ≫ m = kW :=
    CommRingCat.hom_ext (nativeSameFClosedFibreFaceRead_residue f U W h)
  have middle : Spec.map qW ≫ Spec.map ρ = Spec.map m ≫ Spec.map qU := by
    rw [← Spec.map_comp, ← Spec.map_comp, quotient]
  have sameResidue : Spec.map m ≫ Spec.map kU = Spec.map kW := by
    rw [← Spec.map_comp, residue]
  have sameOld : Spec.map ρ ≫ jU = jW :=
    nativeSameFOpenSpecGammaIncl_face U W h eU eW
  have outer : IsPullback (Spec.map qW) (Spec.map m ≫ Spec.map kU) (Spec.map ρ ≫ (jU ≫ f)) s := by
    rw [sameResidue, ← Category.assoc, sameOld]
    exact nativeSameFClosedFibreChart_isPullback f W eW
  have lower : IsPullback (Spec.map qU) (Spec.map kU) (jU ≫ f) s :=
    nativeSameFClosedFibreChart_isPullback f U eU
  exact (outer.of_bot middle lower).flip

#print axioms nativeSameFClosedFibreFace_isPullback_overAffine
end HigherReconstruction.D5ActualAffine
end
