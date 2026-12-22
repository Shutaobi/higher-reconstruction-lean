import D5ActualDualViaFunctionalBlockSections
import D5ActualMeetFunctionalBlockBijection
import D5ActualMeetEndModuleSheafAffineEvalLinearEquiv

/-! The constructed native dual has the actual affine linear dual
frame. The module and its evaluation maps are the previously
constructed fixed block of the same O × T. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

def nativeActualDualViaFunctionalBlock_affineFrame
    (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules)
    (pt : NativeActualTPointwiseSplit (nativeActualFunctionalBlockAmbient T) j.opensRange) :
    { d : chartSections j.opensRange (nativeActualDualViaFunctionalBlock T) ≃ₗ[chartRing j.opensRange]
        NativeActualFunctionalOnOpen T j.opensRange //
      ∀ x, d x = nativeActualMeetInsideMorphismRead j.opensRange j.opensRange le_rfl
        (nativeActualDualSectionMeetHom T j.opensRange x) } := by
  let W := j.opensRange
  let B := nativeActualFunctionalBlockAmbient T
  let Q := nativeActualDualViaFunctionalBlock T
  let e := nativeActualMeetEndModuleSheafAffineEvalLinearEquiv j B pt
  let k := (kernel.ι (nativeActualFunctionalBlockKernelMap T)).val.app (op W)
  let G : chartSections W Q →ₗ[chartRing W] NativeActualEndOnOpen B W := e.toLinearMap.comp k.hom
  let q : chartSections W B →ₗ[chartRing W] chartRing W :=
    ((Limits.prod.fst : B ⟶ nativeStructureModule X).val.app (op W)).hom
  let i : chartSections W T →ₗ[chartRing W] chartSections W B :=
    ((nativeActualFunctionalBlockBundleInclusion T).val.app (op W)).hom
  let L : chartSections W Q →ₗ[chartRing W] NativeActualFunctionalOnOpen T W :=
    { toFun := fun z => nativeActualFunctionalLinearOutOfBlock T W (G z)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro t
        change q (G (x + y) (i t)) = q (G x (i t)) + q (G y (i t))
        rw [G.map_add, LinearMap.add_apply, q.map_add]
      map_smul' := by
        intro a x
        apply LinearMap.ext
        intro t
        change q (G (a • x) (i t)) = a • q (G x (i t))
        rw [G.map_smul, LinearMap.smul_apply, q.map_smul] }
  have hEnd : Function.Bijective (nativeActualMeetInsideEndRead W W le_rfl B) :=
    e.bijective
  have read (x : chartSections W Q) :
      L x = nativeActualMeetInsideMorphismRead W W le_rfl (nativeActualDualSectionMeetHom T W x) := by
    change nativeActualFunctionalLinearOutOfBlock T W (e (k x)) =
      nativeActualMeetInsideMorphismRead W W le_rfl
        (nativeActualMeetFunctionalOutOfBlock T W (nativeActualDualSectionFixedBlock T W x).val)
    rw [nativeActualMeetFunctionalOutOfBlock_insideRead, nativeActualDualSectionFixedBlock_reads]
    exact congrArg (nativeActualFunctionalLinearOutOfBlock T W)
      (nativeActualMeetEndModuleSheafAffineEvalLinearEquiv_apply j B pt (k x))
  let F : chartSections W Q → NativeActualFunctionalOnOpen T W :=
    fun x => nativeActualMeetInsideMorphismRead W W le_rfl (nativeActualDualSectionMeetHom T W x)
  have eq : (fun x => L x) = F := funext read
  have hF : Function.Bijective F :=
    (nativeActualMeetInsideFunctionalRead_bijective T W hEnd).comp (nativeActualDualSectionMeetHom T W).bijective
  have hL : Function.Bijective L := (congrArg (fun f => Function.Bijective f) eq).mpr hF
  exact ⟨LinearEquiv.ofBijective L hL, read⟩

#print axioms nativeActualDualViaFunctionalBlock_affineFrame
end HigherReconstruction.D5ActualAffine
end
