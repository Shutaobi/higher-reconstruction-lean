import HigherReconstruction.DiagonalSignedDefect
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


theorem weighted (z : D.bar.cycles p) : Weight g p (symbol z) :=
  fun w => symbol_grade z (word_grade g w)

def toWalk (z : D.bar.cycles p) : Walk.Cycle B (p+1) :=
  ⟨read N (weighted z),Reads.linear (reads N (weighted z)),
    (Reads.closed_iff (reads N (weighted z))).mpr (symbol_closed z)⟩

theorem toWalk_reads (z : D.bar.cycles p) :
    Reads N (toWalk N z).terms (symbol z) := reads N (weighted z)

theorem barRep (c : Walk.Cycle B (p+1)) :
    ∃ z : D.bar.cycles p, symbol z = expand N c.terms :=
  Splice.cycle_of_defect (weight N c.terms)
    ((Reads.closed_iff (expands N _ c.linear)).mp c.cycle)

def toBar (c : Walk.Cycle B (p+1)) : D.bar.cycles p :=
  (barRep N c).choose

theorem toBar_symbol (c : Walk.Cycle B (p+1)) :
    symbol (toBar N c) = expand N c.terms :=
  (barRep N c).choose_spec

theorem toBar_reads (c : Walk.Cycle B (p+1)) :
    Reads N c.terms (symbol (toBar N c)) := by
  rw [toBar_symbol]
  exact expands N c.terms c.linear

theorem ext {c e : Walk.Cycle B (p+1)} (h : @c.terms = @e.terms) : c = e := by
  cases c; cases e; congr

def cycles (p : ℤ) : Walk.Cycle B (p+1) ≃ D.bar.cycles p where
  toFun := toBar N
  invFun := toWalk N
  left_inv c := ext (Reads.unique (toWalk_reads N _) (toBar_reads N c))
  right_inv z := Splice.symbol_inj (Reads.tensor_unique (toBar_reads N _) (toWalk_reads N z))

#print axioms toWalk_reads
#print axioms toBar_reads
#print axioms cycles

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
