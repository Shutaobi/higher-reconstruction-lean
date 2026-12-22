import HigherReconstruction.PeifferNodeBasic
import HigherReconstruction.PeifferNodeDepth
import HigherReconstruction.PeifferNodeTails

/-! # The completed node is basic modifying with three-dimensional endomorphism algebra
The depth witnesses concern the actual modules, not proxies having the same rank.
The global dimension assertion is the right one; no assumption about all
localized global dimensions is bundled into it. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient.Recognition.Periodic
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (r : Reflection k S)
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1400000

def MCMThree (R V : Type u) [CommRing R] [IsLocalRing R] [AddCommGroup V]
    [Module R V] : Prop :=
  PrimeGrowth.Three R ∧ Module.Finite R V ∧ Depth.AtLeast R V 3

structure Modifying [IsLocalRing r.base] : Prop where
  base : MCMThree r.base r.base
  generator : MCMThree r.base r.V
  odd : MCMThree r.base r.anti
  endomorphism : MCMThree r.base r.E
  reflexive : ReflexiveChart r
  basic : BasicChart r
  global : r.ThreeActual

attribute [local instance] HigherReconstruction.Periodic.Cat.finite_prod
variable {r} [NeZero (2:k)]

theorem modifying_of [IsLocalRing r.base] (P : r.Axes) (dim : PrimeGrowth.Three r.base)
    (dep : DepthChart r) (bas : BasicChart r) (ref : ReflexiveChart r)
    (gl : r.ThreeActual) : Modifying r := by
  haveI := r.finite
  haveI : Module.Finite r.base S := Module.Finite.equiv r.split
  haveI : Module.Finite r.base r.E := Module.Finite.equiv (Reflection.coordinateEquiv P)
  exact ⟨⟨dim,inferInstance,dep.1⟩,⟨dim,inferInstance,dep.2.1⟩,
    ⟨dim,inferInstance,dep.2.2.1⟩,⟨dim,inferInstance,dep.2.2.2⟩,ref,bas,gl⟩

attribute [local instance] fixed_local
theorem node_modifying (k : Type u) [Field k] [NeZero (2:k)] : Modifying (reflection k) :=
  modifying_of (axes k) (node_dimension k) (node_depth k) (node_basic k)
    (node_reflexive k) (exact_three k)

#print axioms node_modifying
end HigherReconstruction.ResidueDual.Node
