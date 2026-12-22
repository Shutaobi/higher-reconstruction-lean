import HigherReconstruction.D5GeoMcKayCovariantDual
import HigherReconstruction.HKDepth

/-! Make the reflexive extension on the actual completed central D₅ ring,
using its already computed regular pair. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open Edge Disk GenericDoubleRoot Singular Affine Cech
open McKayCovariant
attribute [local instance] Disk.Ordered.scalars local_ring noeth Fibre.MF.scalars
universe u
variable {K : Type u} [Field K] [CharZero K]
  {S W G : Type u} [CommRing S] [Algebra (centralRing K) S]
  [AddCommGroup W] [Module S W] [Module (centralRing K) W] [IsScalarTower (centralRing K) S W]
  (a : G → S ≃ₐ[centralRing K] S) (u : G → W →ₗ[centralRing K] W)
  (hi : Function.Injective (algebraMap (centralRing K) S))
  (hs : ∀ x : scalarFixed a, ∃ r, algebraMap (centralRing K) S r = x.val)
local notation "R₀" => centralRing K
local notation "x₀" => overRing (0:K) (Local.dy (0:K))
local notation "y₀" => overRing (0:K) (Local.dz (0:K))
local notation "eval₀" => (McKayCovariant.evaluate a u (LinearEquiv.toLinearMap (scalarBack a hi hs)))

theorem central_regular : RegularPair x₀ y₀ := by
  have p := central_pair (0:K)
  refine ⟨p.first,?_⟩
  rintro z ⟨w,e⟩
  obtain ⟨v,hv⟩ := p.second z w e
  exact ⟨v,hv.symm⟩

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def centralCovariantDual [Module.IsReflexive R₀ (contravariant a u)]
    (at_x : Function.Bijective (RegularPair.localized (P:=contravariant a u)
      (T:=Module.Dual R₀ (covariant u)) x₀ eval₀))
    (at_y : Function.Surjective (RegularPair.localized (P:=contravariant a u)
      (T:=Module.Dual R₀ (covariant u)) y₀ eval₀)) :
    contravariant a u ≃ₗ[R₀] Module.Dual R₀ (covariant u) :=
  extendEvaluation a u (scalarBack a hi hs).toLinearMap (central_regular (K:=K)) at_x at_y

local notation "σ" => Equiv.swap (3 : V) 4

/-- Under actual covariant module presentations, the dual comparison
used by onColumns_of_opposite_marked is induced by evaluation. -/
def markedCovariantDual [Module.IsReflexive R₀ (contravariant a u)]
    (at_x : Function.Bijective (RegularPair.localized (P:=contravariant a u)
      (T:=Module.Dual R₀ (covariant u)) x₀ eval₀))
    (at_y : Function.Surjective (RegularPair.localized (P:=contravariant a u)
      (T:=Module.Dual R₀ (covariant u)) y₀ eval₀))
    (A : V → Type u) [∀ j, AddCommGroup (A j)] [∀ j, Module R₀ (A j)] (j : V)
    (chosen : A j ≃ₗ[R₀] covariant u)
    (dualCharacter : contravariant a u ≃ₗ[R₀] A (σ j)) :
    Module.Dual R₀ (A j) ≃ₗ[R₀] A (σ j) :=
  (chosen.symm.dualMap.trans (centralCovariantDual a u hi hs at_x at_y).symm).trans dualCharacter

def markedCovariantDual_of_character [Module.IsReflexive R₀ (contravariant a u)]
    (at_x : Function.Bijective (RegularPair.localized (P:=contravariant a u)
      (T:=Module.Dual R₀ (covariant u)) x₀ eval₀))
    (at_y : Function.Surjective (RegularPair.localized (P:=contravariant a u)
      (T:=Module.Dual R₀ (covariant u)) y₀ eval₀))
    (A : V → Type u) [∀ j, AddCommGroup (A j)] [∀ j, Module R₀ (A j)] (j : V)
    (chosen : A j ≃ₗ[R₀] covariant u)
    {W' : Type u} [AddCommGroup W'] [Module R₀ W']
    (u' : G → W' →ₗ[R₀] W') (dual : W' ≃ₗ[R₀] (W →ₗ[S] S))
    (onto : ∀ g, Function.Surjective (u g))
    (twist : ∀ g w v, dual (u' g w) (u g v) = a g (dual w v))
    (chosen' : A (σ j) ≃ₗ[R₀] covariant u') :
    Module.Dual R₀ (A j) ≃ₗ[R₀] A (σ j) :=
  markedCovariantDual a u hi hs at_x at_y A j chosen
    ((fixedDualCharacter a u u' dual onto twist).symm.trans chosen'.symm)

#print axioms markedCovariantDual_of_character
#print axioms central_regular
#print axioms centralCovariantDual
#print axioms markedCovariantDual
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
