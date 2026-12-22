import HigherReconstruction.DiagonalBRTVActualFibreAnnihilatedLinear31

/-! The same original Cartier presentation on each coordinate of a
finite free term. This kills precisely F multiples, not an additional
relation coming from a different quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
universe u v
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {J : Type v}
variable {F : P k I} (s : Fibre k R F)

def nativeFibreFreeCoordsPi31 (J : Type v) :
    letI : Module (P k I) (J → R) := Module.compHom (J → R) s.π.toRingHom
    (J → P k I) →ₗ[P k I] (J → R) := by
  letI : Module (P k I) (J → R) := Module.compHom (J → R) s.π.toRingHom
  exact {
    toFun := fun a j => s.π (a j)
    map_add' := fun a b => funext fun j => map_add s.π (a j) (b j)
    map_smul' := fun a b => funext fun j => map_mul s.π a (b j) }

theorem nativeFibreFreeCoordsPi_read31 (x : J → P k I) (j : J) :
    nativeFibreFreeCoordsPi31 s J x j = s.π (x j) := rfl

theorem nativeFibreFreeCoordsPi_surj31 : Function.Surjective (nativeFibreFreeCoordsPi31 s J) := by
  intro y
  exact ⟨fun j => nativeFibreScalarLift31 s (y j), funext fun j => nativeFibreScalarLift_pi31 s (y j)⟩

theorem nativeFibreFreeCoordsPi_eqZero31 (x : J → P k I) :
    nativeFibreFreeCoordsPi31 s J x = 0 ↔ ∃ a : J → P k I, F • a = x := by
  constructor
  · intro h
    have hh (j : J) : ∃ v : P k I, F * v = x j := by
      have h0 : s.π (x j) = 0 := congrFun h j
      obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp ((s.eq_zero (x j)).mp h0)
      exact ⟨v,hv.symm⟩
    choose v hv using hh
    exact ⟨v,funext hv⟩
  · rintro ⟨a,rfl⟩
    funext j
    change s.π (F * a j) = 0
    rw [map_mul,s.kill,zero_mul]

#print axioms nativeFibreFreeCoordsPi_read31
#print axioms nativeFibreFreeCoordsPi_surj31
#print axioms nativeFibreFreeCoordsPi_eqZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
