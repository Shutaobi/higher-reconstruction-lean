import HigherReconstruction.DiagonalBRTVBoundedHomLeibniz

/-!
# Identity and bilinearity on the literal bounded dg Hom

The identity is the existing component identity linear map. Composition
is the previously checked componentwise operation, not a substitute
category. The square, associativity and graded Leibniz remain inherited
from their exact predecessor proofs.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh

open DiagonalTower (Chain)

universe u
variable {R : Type u} [CommRing R]
variable {A B C : BoundedCoh R}

/-- Literal degree-zero dg identity. -/
def idHom (A : BoundedCoh R) : Homogeneous A A 0 := fun _ => LinearMap.id

theorem idHom_closed (A : BoundedCoh R) : delta 0 (idHom A) = 0 := by
  apply (delta_zero_iff (idHom A)).mpr
  intro i x
  rfl

theorem comp_id_left {q : ℤ} (f : Homogeneous A B q) :
    compose (idHom B) f = regrade (Int.add_zero q).symm f := by
  funext i
  apply LinearMap.ext
  intro x
  exact (compose_eval _ _ i x).trans (by rfl)

theorem comp_id_right {q : ℤ} (f : Homogeneous A B q) :
    compose f (idHom A) = regrade (Int.zero_add q).symm f := by
  funext i
  apply LinearMap.ext
  intro x
  exact (compose_eval _ _ i x).trans (by rfl)

theorem comp_add_left {p q : ℤ} (g h : Homogeneous B C q) (f : Homogeneous A B p) :
    compose (g+h) f = compose g f + compose h f := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [compose_eval, Pi.add_apply, LinearMap.add_apply, map_add]

theorem comp_add_right {p q : ℤ} (g : Homogeneous B C q) (f h : Homogeneous A B p) :
    compose g (f+h) = compose g f + compose g h := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [compose_eval, Pi.add_apply, LinearMap.add_apply, map_add]

theorem comp_smul_left {p q : ℤ} (c : R) (g : Homogeneous B C q) (f : Homogeneous A B p) :
    compose (c • g) f = c • compose g f := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [compose_eval, Pi.smul_apply, LinearMap.smul_apply, map_smul]

theorem comp_smul_right {p q : ℤ} (c : R) (g : Homogeneous B C q) (f : Homogeneous A B p) :
    compose g (c • f) = c • compose g f := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [compose_eval, Pi.smul_apply, LinearMap.smul_apply, map_smul]

/-- Native degree-zero chain maps, not another chosen dg arrow. -/
def nativeCycles (A B : BoundedCoh R) :
    Chain A.cochain B.cochain ≃ {g : Homogeneous A B 0 // delta 0 g = 0} where
  toFun := ofChain (A:=A) (B:=B)
  invFun := fun g => chainFromCycle g.val g.property
  left_inv := by
    intro g
    cases g
    rfl
  right_inv := by
    intro g
    apply Subtype.ext
    rfl

theorem nativeCycles_comp (g : Chain B.cochain C.cochain) (f : Chain A.cochain B.cochain) :
    (nativeCycles A C (Chain.comp g f)).val =
      compose (nativeCycles B C g).val (nativeCycles A B f).val :=
  ofChain_comp g f

#print axioms idHom_closed
#print axioms comp_id_left
#print axioms comp_id_right
#print axioms comp_add_left
#print axioms comp_add_right
#print axioms comp_smul_left
#print axioms comp_smul_right
#print axioms nativeCycles
#print axioms nativeCycles_comp

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
