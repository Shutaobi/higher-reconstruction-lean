import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorFullGenerators31

/-! Exterior Leibniz on both actual direct limits, without
assuming representatives for arbitrary cochains: both sides
are bilinear and agree on every pair of canonical generators.
Internal Leibniz and category associativity are independent. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularHom (Limit j)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupFull_exterior_leibniz31 (r s : ℤ)
    (a : Limit k A B r) (b : Limit k B C s) :
    omegaExteriorFull31 k A C (r+s) (boundedCupFull31 k r s a b) =
    omegaFullDegree31 k A C (cupInternalRightDegree31 r s)
      (boundedCupFull31 k r (s+1) a (omegaExteriorFull31 k B C s b)) +
    exteriorSign k s • omegaFullDegree31 k A C (cupInternalLeftDegree31 r s)
      (boundedCupFull31 k (r+1) s (omegaExteriorFull31 k A B r a) b) := by
  let T := Limit k A C ((r+s)+1)
  let I := Limit k A B r
  let J := Limit k B C s
  let F : I →ₗ[k] J →ₗ[k] T :=
    { toFun := fun x => (omegaExteriorFull31 k A C (r+s)).comp
          (boundedCupFull31 k (C:=C) r s x)
      map_add' := by intro x y; simp only [map_add,LinearMap.comp_add]
      map_smul' := by intro c x; simp only [RingHom.id_apply,map_smul,LinearMap.comp_smul] }
  let G : I →ₗ[k] J →ₗ[k] T :=
    { toFun := fun x => ((omegaFullDegree31 k A C (cupInternalRightDegree31 r s)).comp
          (boundedCupFull31 k (C:=C) r (s+1) x)).comp (omegaExteriorFull31 k B C s)
      map_add' := by intro x y; simp only [map_add,LinearMap.comp_add,LinearMap.add_comp]
      map_smul' := by intro c x; simp only [RingHom.id_apply,map_smul,LinearMap.comp_smul,LinearMap.smul_comp] }
  let H : I →ₗ[k] J →ₗ[k] T :=
    { toFun := fun x => (omegaFullDegree31 k A C (cupInternalLeftDegree31 r s)).comp
          (boundedCupFull31 k (C:=C) (r+1) s (omegaExteriorFull31 k A B r x))
      map_add' := by intro x y; simp only [map_add,LinearMap.comp_add]
      map_smul' := by intro c x; simp only [RingHom.id_apply,map_smul,LinearMap.comp_smul] }
  have h : F = G + exteriorSign k s • H := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a₀
    apply Module.DirectLimit.hom_ext
    intro uₒ
    apply LinearMap.ext
    intro b₀
    exact boundedCupFull_exterior_leibniz_jj31 k r s t uₒ a₀ b₀
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) b

#print axioms boundedCupFull_exterior_leibniz31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
