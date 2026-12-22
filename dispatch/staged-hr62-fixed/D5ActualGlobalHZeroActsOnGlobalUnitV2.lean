import D5ActualGlobalHZeroActsOnOriginalUnit
import D5ActualModuleDirectImage
import D5ActualRelativeSectionUnitPostcompose
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Read the actual global H⁰ endomorphism on global sections of
the original T. The equality is forced by the checked singleton
slots and genuine sheaf separatedness in the direct image, so it
is an equality on Γ(T), not merely one independently per chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
variable {C : NativeActualCechPullbackData g U T T' aX aY} {P : NativeActualCechLocalizedFaces U T}

theorem ringIso_one_tmul_acts_on_actual_global_unit
    (H : NativeActualGlobalHZeroWithRead C P) (cover : (⨆ i, U i) = ⊤)
    (f : End T) (x : chartSections (⊤ : X.Opens) T) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    evalLinear (g ⁻¹ᵁ (⊤ : X.Opens)) T' (H.ringIso ((1 : A) ⊗ₜ[B] f))
      (C.unitNat.app (op (⊤ : X.Opens)) x) =
    C.unitNat.app (op (⊤ : X.Opens)) (evalLinear ⊤ T f x) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  let f' := H.ringIso ((1 : A) ⊗ₜ[B] f)
  let a := C.unitNat ≫ nativeActualSectionsOnPreimagesMap g f'
  let b := ((PresheafOfModules.toPresheaf _).map f.val) ≫ C.unitNat
  let M := nativeActualModuleDirectImage g T'
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨M.val.presheaf, M.isSheaf⟩
  have hc : (⊤ : X.Opens) ≤ ⨆ s, nativeActualCechZeroOpen U s :=
    le_of_eq (nativeActualCechZeroOpen_cover U cover).symm
  change a.app (op (⊤ : X.Opens)) x = b.app (op (⊤ : X.Opens)) x
  apply F.eq_of_locally_eq' (nativeActualCechZeroOpen U) ⊤ (fun _ => homOfLE le_top) hc
  intro s
  let W := nativeActualCechZeroOpen U s
  let j : op (⊤ : X.Opens) ⟶ op W := (homOfLE le_top).op
  let z : chartSections W T := T.val.presheaf.map j x
  have ha := congrArg (fun k : T.val.presheaf.obj (op (⊤ : X.Opens)) ⟶ F.val.obj (op W) => k x)
    (a.naturality j)
  have hb := congrArg (fun k : T.val.presheaf.obj (op (⊤ : X.Opens)) ⟶ F.val.obj (op W) => k x)
    (b.naturality j)
  calc
    _ = a.app (op W) z := ha.symm
    _ = b.app (op W) z := H.ringIso_one_tmul_acts_on_actual_inverse_section f s z
    _ = _ := hb

#print axioms ringIso_one_tmul_acts_on_actual_global_unit
end HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
end
