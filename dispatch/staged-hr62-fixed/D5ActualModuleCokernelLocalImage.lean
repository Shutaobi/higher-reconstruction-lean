import D5ActualModulePresheafCokernelSheafifySectionV2
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-! The original sheaf-cokernel quotient has covering image sieve.
This is local surjectivity, not surjectivity of global sections
on any affine or on the whole scheme. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u
variable {X : Scheme.{u}} {E I : X.Modules}

theorem nativeActualModuleCokernel_locallySurjective (j : E ⟶ I) :
    PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology X) (cokernel.π j).val := by
  let J := Opens.grothendieckTopology X
  let F := PresheafOfModules.toPresheaf.{u} X.ringCatSheaf.val
  let q := F.map (cokernel.π j.val)
  let η := F.map (nativeActualModulePresheafCokernelSheafifyUnit j)
  let e := nativeActualModulePresheafCokernelSheafifyToLiteral j
  let w := nativeActualModulePresheafCokernelLiteralToSheafify j
  let p := F.map e.val
  let s := F.map w.val
  have split : s ≫ p = 𝟙 _ := calc
    _ = F.map (w ≫ e).val := (F.map_comp w.val e.val).symm
    _ = F.map (𝟙 (cokernel j)).val :=
      congrArg (fun a : cokernel j ⟶ cokernel j => F.map a.val)
        (nativeActualModulePresheafCokernelLiteralToSheafify_comp j)
    _ = _ := F.map_id _
  letI : Presheaf.IsLocallySurjective J q :=
    Presheaf.isLocallySurjective_of_surjective J q
      (fun V => nativeActualModulePresheafCokernel_sectionSurjective j V)
  letI : Presheaf.IsLocallySurjective J η := by
    have hη : η = CategoryTheory.toSheafify J (cokernel j.val).presheaf :=
      PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
        (𝟙 X.ringCatSheaf.val) (cokernel j.val)
    rw [hη]
    infer_instance
  letI : Presheaf.IsLocallySurjective J p :=
    Presheaf.isLocallySurjective_of_surjective J p fun V z =>
      ⟨s.app V z, CategoryTheory.congr_fun (congr_app split V) z⟩
  have fac : q ≫ η ≫ p = F.map (cokernel.π j).val := calc
    _ = F.map (cokernel.π j.val ≫ nativeActualModulePresheafCokernelSheafifyUnit j ≫ e.val) := by
      rw [Functor.map_comp, Functor.map_comp]
    _ = _ := F.congr_map (nativeActualModulePresheafCokernelSheafifyToLiteral_quotientFac j)
  change Presheaf.IsLocallySurjective J (F.map (cokernel.π j).val)
  rw [← fac]
  infer_instance

theorem nativeActualModuleCokernel_section_liftNear (j : E ⟶ I) (W : X.Opens)
    (z : (cokernel j).val.obj (op W)) (x : X) (hx : x ∈ W) :
    ∃ (V : X.Opens) (f : V ⟶ W), x ∈ V ∧
      ∃ y : I.val.obj (op V), (cokernel.π j).val.app (op V) y = (cokernel j).val.map f.op z := by
  let F := PresheafOfModules.toPresheaf.{u} X.ringCatSheaf.val
  let q := F.map (cokernel.π j).val
  let J := Opens.grothendieckTopology X
  letI : Presheaf.IsLocallySurjective J q := nativeActualModuleCokernel_locallySurjective j
  have hs := Presheaf.imageSieve_mem J q (U := op W) z
  obtain ⟨V, f, hf, hxV⟩ := hs x hx
  obtain ⟨y, hy⟩ := hf
  exact ⟨V, f, hxV, y, hy⟩

#print axioms nativeActualModuleCokernel_locallySurjective
#print axioms nativeActualModuleCokernel_section_liftNear
end HigherReconstruction.D5ActualAffine
end
