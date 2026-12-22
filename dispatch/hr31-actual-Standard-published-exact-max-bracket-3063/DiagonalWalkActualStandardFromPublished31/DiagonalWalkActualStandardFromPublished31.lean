import HigherReconstruction.DiagonalWalkKellerOrdinaryInputs31
import HigherReconstruction.DiagonalWalkActualBracketOfPublishedLowen31
import HigherReconstruction.DiagonalWalkActualSingletonCoordinatesOn31

/-! Assemble the literal original native Standard from the two named
ordinary Hochschild inputs and the internal same-map identifications.
The following two coordinate readbacks use the unchanged given Frame,
not a substitute comparison or a new CF statement. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk DiagonalDGA DiagonalTower
open Characteristic.DiagonalBar Characteristic.DiagonalBar.Paint Characteristic.DiagonalBar.Paint.Signed
universe u v
variable {k : Type u} [Field k]
set_option maxHeartbeats 1510000
set_option synthInstance.maxHeartbeats 157000

variable (Js : ∀ C : Category.{u,max u v,0} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
variable (Jl : ∀ C : Category.{u,max u v,(max u v)+1} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
variable (Ks : OrdinaryKellerGraphLaw31.{u,v,0} k) (Kl : OrdinaryKellerGraphLaw31.{u,v,(max u v)+1} k)
variable (Ka : LiteralKellerOrdinaryAcrossRight31.{u,v,(max u v)+1} k)
variable (Kd : LiteralKellerOrdinarySplitGeneration31.{u,v} k)

def actualWalkStandardFromPublished31 : Standard.{u,v} k :=
  actualWalkStandard31 (fun C => (Js C).toExactLaw) (fun C => (Jl C).toExactLaw)
    Ks.toActual Kl.toActual Ka.toActual Kd.toActualStandard

variable {A : Type (max u v)} {g : A → ℤ} {D : Characteristic.RawDG k g}
variable {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)

theorem actualWalkStandardFromPublished_coordinates_read31 (p : ℤ) (c : Cycle (Table.single U) (p+1)) :
    ((actualWalkStandardFromPublished31 Js Jl Ks Kl Ka Kd).uniform.coordinates N).side p
        (ULift.up (actualWalkClass31 c)) = D.bar.cls p (toBar N c) :=
  actualSingletonCoordinatesOn_read31.{u,max u v,(max u v)+1} N
    (actualWalkBracketAtMax31.{u,v,0} (actualWalkBracketOfPublishedLowen31.{u,v,0} (Js (solo U)))) p c

theorem actualWalkStandardFromPublished_coordinates_readZero31 (c : Cycle (Table.single U) 0) :
    ((actualWalkStandardFromPublished31 Js Jl Ks Kl Ka Kd).uniform.coordinates N).side (-1)
        (ULift.up (actualWalkClass31 c)) = D.bar.cls (-1) (MonoObject.symbolAt N c) :=
  actualSingletonCoordinatesOn_readZero31.{u,max u v,(max u v)+1} N
    (actualWalkBracketAtMax31.{u,v,0} (actualWalkBracketOfPublishedLowen31.{u,v,0} (Js (solo U)))) c

#print axioms actualWalkStandardFromPublished31
#print axioms actualWalkStandardFromPublished_coordinates_read31
#print axioms actualWalkStandardFromPublished_coordinates_readZero31
end HigherReconstruction.PointRecovery.Morita.Hoch
end
