import HigherReconstruction.DiagonalGraphValues
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


namespace Hoch
universe r s t
variable {T : Type s} {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T}


/-- A representative model for the low arities of an HH complex.
Its representatives may in particular be all Hochschild cocycles.
The only boundary fact needed here is the arity-zero component
of a coboundary. -/
structure Reading (L : Table.{u,v,w} k S) where
  groups : Values.{u,r} k
  Rep : Type r
  classOf : Rep → groups.X (-1)
  onto : Function.Surjective classOf
  jet : Rep → L.Jet
  coboundary : ∀ x y, classOf x = classOf y → ∀ i,
    ((jet x).z i).val - ((jet y).z i).val ∈ boundaries (L.hom i i) 0

namespace Reading
variable (A : Reading.{u,v,w,r} L)

def act (x : A.groups.X (-1)) : L.Center :=
  (A.jet ((A.onto x).choose)).center

theorem on_rep (x : A.Rep) :
    A.act (A.classOf x) = (A.jet x).center := by
  apply Table.Center.ext
  intro i
  exact (cls_eq _ _).mpr (A.coboundary _ _ (A.onto (A.classOf x)).choose_spec i)

theorem value (x : A.Rep) (i : S) :
    (A.act (A.classOf x)).val i = Table.degreeZero ((A.jet x).z i) := by
  rw [A.on_rep]
  rfl

#print axioms act
#print axioms on_rep
end Reading
end Hoch
end HigherReconstruction.PointRecovery.Morita
end
