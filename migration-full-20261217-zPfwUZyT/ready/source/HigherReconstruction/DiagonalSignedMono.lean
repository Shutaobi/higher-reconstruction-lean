import HigherReconstruction.DiagonalSignedExact
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
    {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
    {x y z m a₀ : Unit} {p q n r t : ℤ}
local notation "B" => (Table.single U)
set_option maxHeartbeats 550000
set_option maxRecDepth 4200


open Terms (Inputs)
open MonoObject (symbolAt symbol_unique)

theorem mono_spell (d : List ℤ) (x : Inputs U.c d) :
    spell N (Walk.mono B () d x) = N.letters d x := by
  induction d with
  | nil => rfl
  | cons i d ih => rw [Walk.mono,spell_cons,ih,Frame.letters]

theorem same_symbol (c : Walk.Cycle B 0) :
    toBar N (p:=-1) (zeroUp c) = symbolAt N c := by
  apply (symbol_unique N c _).mpr
  funext d x
  apply N.injective
  rw [N.Taylor_encode,← mono_spell]
  exact (toBar_reads N (p:=-1) (zeroUp c) (Walk.mono B () d x) (n:=Terms.wt d) (by rw [Walk.mono_degree];omega)).symm

/-- In particular each coderivation cycle is returned exactly, not
merely modulo coboundaries or only at its zero and unary parts. -/
theorem all_symbols (z : D.bar.cycles (-1)) :
    symbolAt N (zeroDown (toWalk N z)) = z := by
  rw [← same_symbol]
  exact (cycles N (-1)).right_inv z

theorem exact_symbol (c d : Walk.Cycle B 0) :
    D.bar.cls (-1) (symbolAt N c) = D.bar.cls (-1) (symbolAt N d) ↔
      Walk.Cohomologous c d := by
  rw [← same_symbol,← same_symbol]
  exact degree_zero N _ _

#print axioms same_symbol
#print axioms all_symbols
#print axioms exact_symbol

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
