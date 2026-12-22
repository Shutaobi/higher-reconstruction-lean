import HigherReconstruction.KVRead
/-! One and the same chosen dg target for both finite generation witnesses. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
open PointRecovery.Morita DiagonalEnriched DiagonalTower
open scoped Classical
universe u v w a
variable {k : Type u} [Field k] {M : Category.{u,u,v} k} {X : Fin 4 → M.Obj}
variable {A : Type w} {B : Type a} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4700

section
variable {M : Category.{u,u,v} k} {O : Type*} {H : Incidence A O}
    {e t : O} {L : Layout O N} {forgetShift : O → O} {g : A → ℤ}
    {V : Type*} {a : V → ℤ} 

/-- Two finite diagrams, read by the very same chosen rectification.
Both signatures use actual shifted copies, with no additional shift
correction on the matrix slots. -/
theorem ChosenGenerator.matrix_hulls (R : ChosenGenerator k A V N H t)
    (v : R.Valid L forgetShift e g a) (ρ : O → M.Obj) (X₂ X₃ : M.Obj)
    (l₂ : OrderedCells M (ρ e) (((L.active 2).sort (· ≤ ·)).map (ρ ∘ L.atSlot 2)) X₂)
    (l₃ : OrderedCells M (ρ t) (((L.active 3).sort (· ≤ ·)).map (ρ ∘ L.atSlot 3)) X₃)
    {D : FourBases M (four M (ρ t) (ρ e) X₂ X₃)} {Z : D.Rendered B}
    (r₂ : Z.At 0 2 R.base (R.cells.twist 0) (R.cells.twist 2)
      R.cells.inT R.cells.outT R.cells.homT R.cells.t)
    (r₃ : Z.At 1 3 R.base (R.cells.twist 1) (R.cells.twist 3)
      R.cells.inE R.cells.outE R.cells.homE R.cells.e) :
    M.dg.Hull (ρ e) (ρ t) ∧ M.dg.Hull (ρ t) (ρ e) :=
  R.signed_hulls v ρ X₂ X₃ l₂ l₃ (Z:=Z.rectifier) r₂.signed r₃.signed

#print axioms ChosenGenerator.matrix_hulls
end
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
