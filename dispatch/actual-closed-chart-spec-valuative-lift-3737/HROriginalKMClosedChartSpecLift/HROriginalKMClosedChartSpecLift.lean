import D5GeoKMOriginalAffineClosedPoint
import HROriginalKMAffineSpecRead

/-! Schematic lifting through an actual affine chart of a monomorphism.
The generic morphism is restricted via the cartesian chart, not by
discarding its scheme map or replacing it with a point. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMClosedChartSpecLift
open HROriginalKMAffineSpecRead
open HigherReconstruction.D5Contact.HROriginalAffineClosedPoint
universe u

theorem existsUnique_specLift_through_closed_chart
    {V F P Q : CommRingCat.{u}} (ρ : V ⟶ F) (hinj : Function.Injective ρ.hom)
    (q : P ⟶ Q) (hq : Function.Surjective q.hom)
    {X Y : Scheme.{u}} (j : X ⟶ Y) (hm : Mono j) (l : Spec Q ⟶ X) (r : Spec P ⟶ Y)
    (H : IsPullback l (Spec.map q) j r)
    (g : Spec F ⟶ X) (v : Spec V ⟶ Spec P)
    (h : g ≫ j = (Spec.map ρ ≫ v) ≫ r) :
    ∃! w : Spec V ⟶ X, w ≫ j = v ≫ r ∧ Spec.map ρ ≫ w = g := by
  let η : Spec F ⟶ Spec Q := H.lift g (Spec.map ρ ≫ v) h
  have hη₁ : η ≫ l = g := H.lift_fst _ _ _
  have hη₂ : η ≫ Spec.map q = Spec.map ρ ≫ v := H.lift_snd _ _ _
  let t : Q ⟶ F := nativeSpecMapRead η
  let m : P ⟶ V := nativeSpecMapRead v
  have hcat : m ≫ ρ = q ≫ t := by
    have e := congrArg (fun z : Spec F ⟶ Spec P => nativeSpecMapRead z) hη₂.symm
    simpa only [nativeSpecMapRead_comp, nativeSpecMapRead_specMap, m, t] using e
  have hr : ρ.hom.comp m.hom = t.hom.comp q.hom :=
    congrArg (fun z : P ⟶ F => z.hom) hcat
  obtain ⟨k, hk, _⟩ := affineClosedPoint_existsUnique q.hom hq ρ.hom hinj m.hom t.hom hr
  let kcat : Q ⟶ V := CommRingCat.ofHom k
  have hk₁ : q ≫ kcat = m := CommRingCat.hom_ext hk.1
  have hk₂ : kcat ≫ ρ = t := CommRingCat.hom_ext hk.2
  have hs₁ : Spec.map kcat ≫ Spec.map q = v := by
    rw [← Spec.map_comp, hk₁]
    exact nativeSpecMap_from_read v
  have hs₂ : Spec.map ρ ≫ Spec.map kcat = η := by
    rw [← Spec.map_comp, hk₂]
    exact nativeSpecMap_from_read η
  have hj : (Spec.map kcat ≫ l) ≫ j = v ≫ r := by
    calc
      (Spec.map kcat ≫ l) ≫ j = (Spec.map kcat ≫ Spec.map q) ≫ r := by
        simp only [Category.assoc, H.w]
      _ = v ≫ r := congrArg (fun z : Spec V ⟶ Spec P => z ≫ r) hs₁
  refine ⟨Spec.map kcat ≫ l, ⟨hj, ?_⟩, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z : Spec F ⟶ Spec Q => z ≫ l) hs₂).trans hη₁)
  · intro w hw
    letI : Mono j := hm
    apply (cancel_mono j).mp
    exact hw.1.trans hj.symm

#print axioms existsUnique_specLift_through_closed_chart
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMClosedChartSpecLift
