import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.RingTheory.Nilpotent.Basic

/-! Reducedness on every open section ring is local on a genuine scheme
OpenCover. The restrictions and the stalk identification are those of
the actual open immersions, so no artificial cover or model is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u v

theorem nativeSameFReducedOpenSections_of_openCover {Y : Scheme.{u}}
    (C : Scheme.OpenCover.{v} Y)
    (hC : ∀ a (V : (C.X a).Opens), _root_.IsReduced (Γ(C.X a, V)))
    (U : Y.Opens) : _root_.IsReduced (Γ(Y, U)) := by
  constructor
  intro z hz
  obtain ⟨n, hn⟩ := hz
  refine TopCat.Presheaf.section_ext Y.sheaf U z 0 ?_
  intro x hx
  obtain ⟨a, y, hy⟩ := C.exists_eq x
  subst x
  let i := C.f a
  letI : IsOpenImmersion i := C.map_prop a
  letI : IsIso (i.stalkMap y) := LocallyRingedSpace.IsOpenImmersion.stalk_iso i.toLRSHom y
  letI : _root_.IsReduced (Γ(C.X a, i ⁻¹ᵁ U)) := hC a (i ⁻¹ᵁ U)
  have hi : Function.Injective (i.stalkMap y) :=
    (ConcreteCategory.bijective_of_isIso (C := CommRingCat) (i.stalkMap y)).1
  let k := (i.app U).hom
  have hnil : IsNilpotent (k z) := ⟨n, by rw [← map_pow, hn, map_zero]⟩
  have h0 : (i.app U) z = (i.app U) 0 := hnil.eq_zero.trans (map_zero k).symm
  apply hi
  change (i.stalkMap y) ((Y.presheaf.germ U (i.base y) hx) z) =
    (i.stalkMap y) ((Y.presheaf.germ U (i.base y) hx) 0)
  rw [Scheme.stalkMap_germ_apply i U y hx, Scheme.stalkMap_germ_apply i U y hx, h0]

#print axioms nativeSameFReducedOpenSections_of_openCover
end HigherReconstruction.D5ActualAffine
end
