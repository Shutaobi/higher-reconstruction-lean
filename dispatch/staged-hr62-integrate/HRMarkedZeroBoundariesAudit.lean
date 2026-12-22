import HigherReconstruction.DiagonalSignedCoordinates

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch
universe u v r
variable {k : Type u} {A : Type v} [Field k]
  {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
  (P₀ : Hoch.Model.{u,max u v,0,r} (Table.single U))

theorem audit_marked_zero_boundaries (x y : Walk.Cycle (Table.single U) 0) :
    P₀.cls x = P₀.cls y ↔
      D.bar.cls (-1) (MonoObject.symbolAt N x) =
        D.bar.cls (-1) (MonoObject.symbolAt N y) :=
  (P₀.exactness x y).trans (exact_symbol N x y).symm

#print axioms audit_marked_zero_boundaries
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
