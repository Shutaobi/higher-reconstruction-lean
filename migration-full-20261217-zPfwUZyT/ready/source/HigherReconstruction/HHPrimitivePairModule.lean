import HigherReconstruction.HHPrimitivePairRank

/-!
# §4: the bimodule attached to each ordered pair of simples

For condition (iii) ⇒ (ii) we need *every specified pair* (S,T), not
just some pair realizing an abstract simple coefficient. Use the two
commuting actions on Homₖ(S,T) to construct its enveloping module and
the tautological evaluation identification.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.HHBarMap MulOpposite
open scoped TensorProduct
universe u
variable {k R V : Type u} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]

namespace Biaction
variable (D : Actions k R V)

def L : R →ₐ[k] Module.End k V where
  toFun := D.left
  map_one' := LinearMap.ext D.oneLeft
  map_mul' a b := LinearMap.ext (D.mulLeft a b)
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    apply LinearMap.ext
    intro x
    change D.left (algebraMap k R c) x = c • x
    rw [Algebra.algebraMap_eq_smul_one,map_smul,LinearMap.smul_apply,D.oneLeft]

def P : Rᵐᵒᵖ →ₐ[k] Module.End k V where
  toFun a := D.right a.unop
  map_one' := LinearMap.ext D.oneRight
  map_mul' a b := LinearMap.ext (D.mulRight b.unop a.unop)
  map_zero' := map_zero _
  map_add' a b := map_add D.right a.unop b.unop
  commutes' c := by
    apply LinearMap.ext
    intro x
    change D.right (algebraMap k R c) x = c • x
    rw [Algebra.algebraMap_eq_smul_one,map_smul,LinearMap.smul_apply,D.oneRight]

def algebra : Env k R →ₐ[k] Module.End k V :=
  Algebra.TensorProduct.lift (L D) (P D) fun a b => LinearMap.ext (D.commute a b.unop)

def mod : Module (Env k R) V := Module.compHom V (algebra D).toRingHom

theorem tower : letI := mod D; IsScalarTower k (Env k R) V := by
  letI := mod D
  constructor
  intro c a x
  change algebra D (c • a) x = c • algebra D a x
  rw [map_smul,LinearMap.smul_apply]

theorem left (a : R) (x : V) :
    letI := mod D
    letI := tower D
    (actions k R V).left a x = D.left a x := by
  change D.left a (D.right 1 x) = _
  rw [D.oneRight]

theorem right (a : R) (x : V) :
    letI := mod D
    letI := tower D
    (actions k R V).right a x = D.right a x := by
  change D.left 1 (D.right a x) = _
  rw [D.oneLeft]

end Biaction

abbrev Pair.space (i : Pair k R) := i.1.carrier →ₗ[k] i.2.carrier

def Pair.asHom (i : Pair k R) :
    letI := Biaction.mod (pairActions i)
    letI := Biaction.tower (pairActions i)
    AsHom k R i.space := by
  letI := Biaction.mod (pairActions i)
  letI := Biaction.tower (pairActions i)
  exact {
    source := i.1
    target := i.2
    e := LinearEquiv.refl k _
    left := fun a v x => LinearMap.congr_fun (Biaction.left (pairActions i) a v) x
    right := fun a v x => LinearMap.congr_fun (Biaction.right (pairActions i) a v) x }

theorem Pair.asHom_pair (i : Pair k R) :
    letI := Biaction.mod (pairActions i)
    letI := Biaction.tower (pairActions i)
    i.asHom.pair = i := rfl

#print axioms Biaction.algebra
#print axioms Pair.asHom
#print axioms Pair.asHom_pair
end HigherReconstruction.HHPrimitive

