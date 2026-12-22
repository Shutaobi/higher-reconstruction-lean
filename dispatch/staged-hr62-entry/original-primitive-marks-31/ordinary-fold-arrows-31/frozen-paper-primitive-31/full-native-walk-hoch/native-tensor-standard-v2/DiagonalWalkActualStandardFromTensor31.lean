import HigherReconstruction.DiagonalWalkActualStandard31
import HigherReconstruction.DiagonalWalkActualSingletonCoordinatesOn31
import HigherReconstruction.DiagonalWalkNativeHochTensorJacobiBridge31

/-! Instantiate the original Standard from the named *ordinary*
all-arity Lowen Jacobi and the literal Keller restriction inputs.
The original given homogeneous frame is retained in every degree. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk DiagonalDGA DiagonalTower
open Characteristic.DiagonalBar Characteristic.DiagonalBar.Paint Characteristic.DiagonalBar.Paint.Signed
universe u v
variable {k : Type u} [Field k]
set_option maxHeartbeats 1510000
set_option synthInstance.maxHeartbeats 156000

variable (Js : ∀ C : Category.{u,max u v,0} k, LiteralOrdinaryTensorMuJacobi31 C.dg)
variable (Jl : ∀ C : Category.{u,max u v,(max u v)+1} k, LiteralOrdinaryTensorMuJacobi31 C.dg)
variable (Ks : LiteralKellerSameSize31.{u,v,0} k) (Kl : LiteralKellerSameSize31.{u,v,(max u v)+1} k)
variable (Ka : LiteralKellerAcrossRight31.{u,v,(max u v)+1} k) (Kd : LiteralKellerDense31.{u,v} k)

def actualWalkStandardFromTensor31 : Standard.{u,v} k :=
  actualWalkStandard31 (fun C => (Js C).toNative.toExactLaw)
    (fun C => (Jl C).toNative.toExactLaw) Ks Kl Ka Kd

variable {A : Type (max u v)} {g : A → ℤ} {D : Characteristic.RawDG k g}
variable {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)

theorem actualWalkStandardFromTensor_coordinates_read31 (p : ℤ) (c : Cycle (Table.single U) (p+1)) :
    ((actualWalkStandardFromTensor31 Js Jl Ks Kl Ka Kd).uniform.coordinates N).side p
        (ULift.up (actualWalkClass31 c)) = D.bar.cls p (toBar N c) :=
  actualSingletonCoordinatesOn_read31 N (actualWalkBracketOfLowen31 ((Js (solo U)).toNative.toExactLaw)) p c

theorem actualWalkStandardFromTensor_coordinates_readZero31 (c : Cycle (Table.single U) 0) :
    ((actualWalkStandardFromTensor31 Js Jl Ks Kl Ka Kd).uniform.coordinates N).side (-1)
        (ULift.up (actualWalkClass31 c)) = D.bar.cls (-1) (MonoObject.symbolAt N c) :=
  actualSingletonCoordinatesOn_readZero31 N (actualWalkBracketOfLowen31 ((Js (solo U)).toNative.toExactLaw)) c

#print axioms actualWalkStandardFromTensor31
#print axioms actualWalkStandardFromTensor_coordinates_read31
#print axioms actualWalkStandardFromTensor_coordinates_readZero31
end HigherReconstruction.PointRecovery.Morita.Hoch
end
