import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Gluing

/-! For a fixed global section, regularity of the literal multiplier
in the actual stalks is local on an actual open cover. Both
directions of local transport use the actual stalk map. -/
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSchemeStalkMultiplication
universe u v

def topStalkRead (X : Scheme.{u}) (x : X) : Γ(X, ⊤) →+* X.presheaf.stalk x :=
  (X.presheaf.germ ⊤ x trivial).hom

def stalkMulInjective (X : Scheme.{u}) (s : Γ(X, ⊤)) : Prop :=
  ∀ x : X, Function.Injective (fun z : X.presheaf.stalk x => topStalkRead X x s * z)

theorem topStalkRead_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (s : Γ(Y, ⊤)) :
    (f.stalkMap x).hom (topStalkRead Y (f.base x) s) = topStalkRead X x (f.appTop.hom s) :=
  LocallyRingedSpace.stalkMap_germ_apply f.toLRSHom ⊤ x trivial s

private theorem mulInjective_equiv_iff {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (d : A) :
    Function.Injective (fun z : B => e d * z) ↔ Function.Injective (fun z : A => d * z) := by
  constructor
  · intro H a b hab
    apply e.injective
    apply H
    simpa only [map_mul] using congrArg e hab
  · intro H a b hab
    apply e.symm.injective
    apply H
    simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg e.symm hab

theorem stalkMulInjective_open_point_iff {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (x : X) (s : Γ(Y, ⊤)) :
    Function.Injective (fun z : X.presheaf.stalk x => topStalkRead X x (f.appTop.hom s) * z) ↔
    Function.Injective (fun z : Y.presheaf.stalk (f.base x) => topStalkRead Y (f.base x) s * z) := by
  let e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  rw [← topStalkRead_naturality f x s]
  exact mulInjective_equiv_iff e (topStalkRead Y (f.base x) s)

theorem stalkMulInjective_pullback_open {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (s : Γ(Y, ⊤)) (h : stalkMulInjective Y s) :
    stalkMulInjective X (f.appTop.hom s) := fun x =>
  (stalkMulInjective_open_point_iff f x s).mpr (h (f.base x))

theorem stalkMulInjective_of_cover {X : Scheme.{u}} (C : Scheme.OpenCover.{v} X)
    (s : Γ(X, ⊤)) (h : ∀ a, stalkMulInjective (C.X a) ((C.f a).appTop.hom s)) :
    stalkMulInjective X s := by
  intro x
  obtain ⟨a, y, rfl⟩ := C.exists_eq x
  exact (stalkMulInjective_open_point_iff (C.f a) y s).mp (h a y)

theorem sectionMulInjective_of_stalkMulInjective (X : Scheme.{u}) (s : Γ(X, ⊤))
    (h : stalkMulInjective X s) : Function.Injective (fun z : Γ(X, ⊤) => s * z) := by
  intro a b hab
  refine TopCat.Presheaf.section_ext X.sheaf ⊤ a b ?_
  intro x hx
  change topStalkRead X x a = topStalkRead X x b
  apply h x
  simpa only [map_mul] using congrArg (topStalkRead X x) hab

#print axioms topStalkRead_naturality
#print axioms stalkMulInjective_open_point_iff
#print axioms stalkMulInjective_pullback_open
#print axioms stalkMulInjective_of_cover
#print axioms sectionMulInjective_of_stalkMulInjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSchemeStalkMultiplication
