import HigherReconstruction.LIChart
import HigherReconstruction.HHBCNativeDown

/-! Cornerwise output agrees with the assembled raw algebra's +d
Taylor table, including the sign of the binary product. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap HHBarMap.DGSide
open HHPrimitive HHPrimitive.COS HHPrimitive.Anchor HHPrimitive.Anchor.Local
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical
universe u v
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
    (S : ShiftRows D E T)

variable (i : Slot.{u})
local notation "A" => (D.dg.atLabel (S.labels.obj i))

theorem chart_on_atom (n : ℤ) (a : IX S i i n) :
    (chart S i).b (diag S i n a) = Assemble.put A n (B S i i n a) :=
  basis_val S i n a

theorem chart_plus_one (n : ℤ) (a : IX S i i n) :
    (chart S i).plus [diag S i n a] =
      narrow S i (n+1) ((Ch S i i).d n (B S i i n a)) := by
  rw [Coordinates.plus_one,chart_on_atom]
  change (chart S i).r.symm (Assemble.d A (Assemble.put A n (B S i i n a))) = _
  rw [Assemble.d_put,chart_put]
  rfl

theorem chart_plus_two (n m : ℤ) (a : IX S i i n) (b : IX S i i m) :
    (chart S i).plus [diag S i n a,diag S i m b] =
      koszulSign k (n-1) • narrow S i (n+m)
        (D.dg.m (show n+m=n+m from rfl) (B S i i n a) (B S i i m b)) := by
  rw [Coordinates.plus_two,Coordinates.raw,chart_on_atom,chart_on_atom]
  change koszulSign k (n-1) • (chart S i).r.symm
    (Assemble.mul A (Assemble.put A n (B S i i n a)) (Assemble.put A m (B S i i m b))) = _
  rw [Assemble.mul_put A (rfl : n+m=n+m),chart_put]
  rfl

theorem plus_actual :
    (chart S i).plus = atObject (inc S) i (raw S) := by
  funext w
  apply Corner.letters_inj (inc S) i
  rw [Corner.read_self _ _ _ (raw_closed S i)]
  match w with
  | [] => rw [Coordinates.plus_nil,map_zero]; rfl
  | [a] =>
    obtain ⟨n,x,rfl⟩ := all_diag S i a
    rw [chart_plus_one,narrow_whole]
    rfl
  | [a,b] =>
    obtain ⟨n,x,rfl⟩ := all_diag S i a
    obtain ⟨m,y,rfl⟩ := all_diag S i b
    rw [chart_plus_two,map_smul,narrow_whole,List.map_cons,List.map_cons,List.map_nil,raw_pair]
  | a::b::c::w => rw [Coordinates.plus_long,map_zero]; rfl

#print axioms chart_on_atom
#print axioms chart_plus_one
#print axioms chart_plus_two
#print axioms plus_actual
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
