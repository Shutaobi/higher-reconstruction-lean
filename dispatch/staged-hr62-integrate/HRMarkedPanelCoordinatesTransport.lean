import HigherReconstruction.DiagonalSignedCoordinates

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch

universe u v r s
variable {k : Type u} {A : Type v} [Field k]
  {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
  {P₀ : Hoch.Model.{u,max u v,0,r} (Table.single U)}
  {Q₀ : Hoch.Model.{u,max u v,0,s} (Table.single U)}

/-- Transport the literal coordinate decoder only along a comparison
whose degree-zero class map carries the same signed representative. -/
def audit_transfer_marked_coordinates (C : MonoObject.Coordinates Q₀ N)
    (f : Hoch.Transfer P₀.groups Q₀.groups) (hf : f.Bij)
    (literal : ∀ c, f.run (-1) (P₀.cls c) = Q₀.cls c) :
    MonoObject.Coordinates P₀ N where
  side p := (f.equiv hf p).trans (C.side p)
  unit := by
    apply (hf (-1)).injective
    rw [f.one,literal,C.unit]
  lie p q x y := by
    change C.side (p+q) (f.run (p+q) (P₀.groups.bracket p q x y)) =
      D.bar.bracket p q (C.side p (f.run p x)) (C.side q (f.run q y))
    rw [f.bracket,C.lie]
  quotient x := by
    change C.side (-1) (f.run (-1) (P₀.cls x)) =
      D.bar.cls (-1) (MonoObject.symbolAt N x)
    rw [literal,C.quotient]

#print axioms audit_transfer_marked_coordinates
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
