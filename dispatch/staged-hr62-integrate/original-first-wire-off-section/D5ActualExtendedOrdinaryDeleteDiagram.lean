import D5ActualNoncommutativeDeletingIdeal
import HigherReconstruction.GKExtended

/-! The literal ordinary deletion of an affine-marked diagram:
the extending vertex and its two attached arrows vanish. The same
five signed Cartan relations, and their actual finite ordering,
survive in the two-sided quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending
open HigherReconstruction.BalancedModel
open Edge
universe u
variable {R B : Type u} [CommRing R] [Ring B] [Algebra R B] {b : Weyl.Vec R}

namespace Extended
variable (D : Extended b B)

abbrev OrdinaryDeleted : Type u := B ⧸ deletingIdeal (D.E none)

def ordinaryDeleteMap : B →ₐ[R] D.OrdinaryDeleted :=
  deletingQuotient (D.E none)

theorem ordinaryDeleteMap_free : D.ordinaryDeleteMap (D.E none) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (deletingIdeal_mem_vertex (D.E none))

theorem ordinaryDeleteMap_U : D.ordinaryDeleteMap D.U = 0 := by
  have h := congrArg D.ordinaryDeleteMap D.sourceU
  simpa only [map_mul, ordinaryDeleteMap_free, zero_mul] using h.symm

theorem ordinaryDeleteMap_Z : D.ordinaryDeleteMap D.Z = 0 := by
  have h := congrArg D.ordinaryDeleteMap D.targetZ
  simpa only [map_mul, ordinaryDeleteMap_free, mul_zero] using h.symm

def ordinaryDeletedDiagram : Diagram b D.OrdinaryDeleted where
  E a := D.ordinaryDeleteMap (D.E (some a))
  X a := D.ordinaryDeleteMap (D.X a)
  ortho a b := by
    by_cases h : a = b
    · subst b
      simpa only [map_mul, if_pos rfl] using congrArg D.ordinaryDeleteMap (D.ortho (some a) (some a))
    · have h' : (some a : Option V) ≠ some b := fun h'' => h (Option.some.inj h'')
      simpa only [map_mul, if_neg h, if_neg h', map_zero] using
        congrArg D.ordinaryDeleteMap (D.ortho (some a) (some b))
  source a := by simpa only [map_mul] using congrArg D.ordinaryDeleteMap (D.source a)
  target a := by simpa only [map_mul] using congrArg D.ordinaryDeleteMap (D.target a)
  first := by simpa only [map_mul, map_smul] using congrArg D.ordinaryDeleteMap D.first
  second := by
    simpa only [map_mul, map_smul, map_sub, ordinaryDeleteMap_Z, zero_mul, sub_zero] using
      congrArg D.ordinaryDeleteMap D.second
  fork := by simpa only [map_mul, map_smul, map_add, map_sub] using congrArg D.ordinaryDeleteMap D.fork
  pos := by simpa only [map_mul, map_smul] using congrArg D.ordinaryDeleteMap D.pos
  neg := by simpa only [map_mul, map_smul] using congrArg D.ordinaryDeleteMap D.neg

theorem ordinaryDeleted_full : Full D.ordinaryDeletedDiagram := by
  change D.ordinaryDeleteMap (D.E (some 0)) + D.ordinaryDeleteMap (D.E (some 1)) +
    D.ordinaryDeleteMap (D.E (some 2)) + D.ordinaryDeleteMap (D.E (some 3)) +
      D.ordinaryDeleteMap (D.E (some 4)) = 1
  simpa only [map_add, map_one, ordinaryDeleteMap_free, zero_add] using congrArg D.ordinaryDeleteMap D.one

#print axioms ordinaryDeleteMap_free
#print axioms ordinaryDeleteMap_U
#print axioms ordinaryDeleteMap_Z
#print axioms ordinaryDeletedDiagram
#print axioms ordinaryDeleted_full
end Extended
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending
end
