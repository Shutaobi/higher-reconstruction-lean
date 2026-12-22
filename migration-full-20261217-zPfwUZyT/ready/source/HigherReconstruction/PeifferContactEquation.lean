import HigherReconstruction.HHBarCharHExtPolarComparison
import HigherReconstruction.PeifferContactEquiv
import HigherReconstruction.PeifferContactDrop
import HigherReconstruction.PeifferNodeMorse

/-! # §5.3, terminal algebra after the residual comparison of §3

The inputs here are two independent equations, not predetermined
numbers of variables. No categorical or numerical assertion is made
about how the smaller contact equivalence is obtained. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar PrimeGrowth Periodic
universe u
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 6500

omit [CharZero k] in
theorem split_contact : Contact E.F (E.split M).potential :=
  ⟨E.move M,1,isUnit_one,(E.moved M).trans (one_mul _).symm⟩

def ResidualContact : Prop :=
  Contact (E.split M).normalized.h (F.split M).normalized.h

def ReadPoint : Prop :=
  (E.split M).normalized.Recovered (F.split M).normalized

variable [IsDomain R] [IsDomain S]
theorem finish (roots : HHPrimitive.Block.RootCondition k) (d : Three R) (d' : Three S)
    (read : E.ReadPoint F M) (c : E.ResidualContact F M) :
    Fintype.card (E.pairIndex M) = Fintype.card (F.pairIndex M) ∧
    Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S) := by
  let A := E.split M
  let B := F.split M
  have ho : A.o.isSome = B.o.isSome := read.2.1
  have h : Contact A.h B.h := A.residual_contact.trans
    (Contact.trans c B.residual_contact.symm)
  have count := A.pair_count B (E.chart M) (F.chart M) d d' roots ho h
  have x : Contact E.F F.F := (E.split_contact M).trans
    ((A.extend_contact B roots ho h count).trans (F.split_contact M).symm)
  obtain ⟨e⟩ := x.quotient
  exact ⟨count,x,⟨(E.coords.trans e).trans F.coords.symm⟩⟩

#print axioms finish
end HigherReconstruction.ResidueDual.Node.Chart.Equation

