import HigherReconstruction.DiagonalPaintIdentity

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights
open Prism
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {W : Prism.Odd D} {t : k}
    {B : Table.{u,max u v,0} k Bool} {x y z m : Bool}
    {p q n : ℤ}
set_option maxHeartbeats 800000
set_option maxRecDepth 4000


namespace MonoObject
variable {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
open Table.Walk PointRecovery.Morita.Hoch
universe r

/-- One-object coordinate convention for a *graded* Hochschild model.
The representative map, "symbolAt", is defined above on each actual
cycle and is *not* part of the data. The input here just says that the
chosen graded model has the usual unit and bracket in those coordinates.
This is not an assertion that Keller proves an arbitrary model has these
properties: they are conventions on how the model is supplied. -/
structure Coordinates (P : Hoch.Model.{u,max u v,0,r} (Table.single U)) (N : Frame D U) where
  side : ∀ p, P.groups.X p ≃ₗ[k] D.bar.HH p
  unit : P.groups.one = P.cls (Cycle.fromCenter (strictUnit U))
  lie : ∀ p q x y, side (p+q) (P.groups.bracket p q x y) =
    D.bar.bracket p q (side p x) (side q y)
  quotient : ∀ x, side (-1) (P.cls x) = D.bar.cls (-1) (symbolAt N x)

def values (D : RawDG k g) (e : D.bar.HH (-1)) : Values.{u,max u v} k where
  X := D.bar.HH
  add _ := inferInstance
  mod _ := inferInstance
  one := e
  bracket := D.bar.bracket

namespace Coordinates
variable {P : Hoch.Model.{u,max u v,0,r} (Table.single U)} {N}
    (a : Coordinates P N) {e : D.bar.HH (-1)}
    (h : D.bar.cls (-1) (identityAt N) = e)

include h in
theorem preserves : a.side (-1) P.groups.one = e := by
  rw [a.unit,a.quotient]; exact h

def decoder (h : D.bar.cls (-1) (identityAt N) = e) :
    Decoder P (values D e) (D.bar.cycles (-1)) (D.bar.cls (-1)) N.Taylor where
  run := {
    run p := (a.side p).toLinearMap
    one := a.preserves h
    bracket := a.lie }
  bij p := (a.side p).bijective
  rep := symbolAt N
  literal := symbolAt_eq N
  quotient := a.quotient

#print axioms preserves
#print axioms decoder
end Coordinates

end MonoObject
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end
