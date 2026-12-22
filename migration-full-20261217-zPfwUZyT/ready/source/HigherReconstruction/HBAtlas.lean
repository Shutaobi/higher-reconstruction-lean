import HigherReconstruction.HBSlot
import HigherReconstruction.PeifferStableMap

/-!
# The free column of the pushforward algebra, before cutting
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R Γ P Q M : Type u} [CommRing R] [Ring Γ] [Algebra R Γ]
  [Ring P] [Algebra R P] [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module R M]
set_option maxHeartbeats 1300000
open FiniteQuotient FiniteQuotient.Standard
abbrev Tag := Fin 5



/-- The pushforward isomorphism and the same six idempotents on
sections. No comparison on the central surface is included. -/
structure Atlas (R Γ M : Type u) [CommRing R] [Ring Γ] [Algebra R Γ]
    [AddCommGroup M] [Module R M] where
  u : Γ ≃ₐ[R] Module.End R (R × M)
  v : Option Tag → Γ
  ortho : ∀ i j, v i * v j = if i=j then v i else 0
  total : v none + ∑ i : Tag, v (some i) = 1
  free : u (v none) = (C R M).e

namespace Atlas
variable (D : Atlas R Γ M)

def place : M →ₗ[R] Γ where
  toFun x := D.u.symm ((LinearMap.fst R R M).smulRight (0,x))
  map_add' x y := by
    rw [←map_add]
    apply congrArg D.u.symm
    apply LinearMap.ext
    intro v
    change v.1 • ((0:R),x+y) = v.1 • ((0:R),x) + v.1 • ((0:R),y)
    rw [←smul_add]
    simp
  map_smul' a x := by
    rw [←map_smul]
    apply congrArg D.u.symm
    apply LinearMap.ext
    intro v
    change v.1 • ((0:R),a • x) = a • v.1 • ((0:R),x)
    rw [smul_comm a]
    simp

def read : Γ →ₗ[R] M where
  toFun a := (D.u a (1,0)).2
  map_add' x y := by rw [map_add];rfl
  map_smul' a x := by rw [map_smul];rfl

theorem place_on (x : M) (y : R × M) :
    D.u (D.place x) y = y.1 • ((0:R),x) := by
  change D.u (D.u.symm _) y = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem read_place (x : M) : D.read (D.place x) = x := by
  change (D.u (D.place x) (1,0)).2 = x
  rw [D.place_on]
  simp

theorem place_injective : Function.Injective D.place :=
  Function.LeftInverse.injective D.read_place

theorem place_read (a : Γ) :
    D.place (D.read a) = (1-D.v none)*a*D.v none := by
  apply D.u.injective
  rw [map_mul,map_mul,map_sub,map_one,D.free,←push_one]
  apply LinearMap.ext
  intro y
  rw [D.place_on]
  change y.1 • ((0:R),(D.u a (1,0)).2) = ((0:R),(D.u a (y.1,0)).2)
  have eq : (y.1,(0:M)) = y.1 • ((1:R),(0:M)) :=
    Prod.ext (mul_one _).symm (smul_zero _).symm
  rw [eq,map_smul]
  simp

#print axioms place
#print axioms place_read
end Atlas

end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

