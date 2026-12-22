import HigherReconstruction.DiagonalGraphWords
import HigherReconstruction.DiagonalGraphStrict
import HigherReconstruction.DiagonalGraphSingleton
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


open Terms
namespace Reading
variable {A : Reading.{u,v,w,r} L} {B : Reading.{u,v,s,t} M}

/-- All monochrome terms of a cochain, on homogeneous inputs.
No cochain restricted to a single object is truncated at arity one. -/
structure Loops (A : Reading.{u,v,w,r} L) where
  run : A.Rep → ∀ i, Output (L.hom i i)
  empty : ∀ x i, run x i [] PUnit.unit = ((A.jet x).z i).val

namespace Loops
variable (U : A.Loops) (V : B.Loops) (F : L.Embedding M)

def StrictLift : Prop := ∀ z : L.Strict, ∃ x : A.Rep, (A.jet x).z = z.z ∧
    ∀ i d, d ≠ [] → ∀ a, U.run x i d a = 0

/-- A literal pullback agrees after applying the dg functor to the
output and after applying it to every input separately. -/
def Pull (x : A.Rep) (y : B.Rep) : Prop :=
  ∀ i, Along (F.arrow.f i i) (U.run x i) (V.run y (F.obj i))

def Restricts : Prop :=
  (∀ i j n, Function.Bijective (F.push i j n)) →
  ∀ y : B.Rep, ∃ x : A.Rep, U.Pull V F x y

theorem head {x : A.Rep} {y : B.Rep} (d : U.Pull V F x y) (i : S) :
    F.push i i 0 ((A.jet x).z i).val = ((B.jet y).z (F.obj i)).val := by
  rw [← U.empty,← V.empty]
  exact d i [] PUnit.unit

#print axioms head
end Loops
end Reading
end Hoch
end HigherReconstruction.PointRecovery.Morita
end
