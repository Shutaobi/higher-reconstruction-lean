import HigherReconstruction.DiagonalSignedCycles
import HigherReconstruction.DiagonalPaintSolo

/-! The two existing native realizations of the literal one-object
degree-zero Walk cycle are exactly the same coderivation. Compare
their whole Taylor outputs on the same list of homogeneous inputs,
not merely the empty coefficient or the unit. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Table
open Table.Walk PointRecovery.Morita.Terms
open DiagonalDGA BarTriangular BarCoderivation BarMarked HHBarMap
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
  {D : RawDG k g} {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)

theorem audit_spell_literal_mono31 (d : List ℤ) (x : Inputs U.c d) :
    spell N (mono (Table.single U) () d x) = N.letters d x := by
  induction d with
  | nil => rfl
  | cons i d ih =>
    rw [mono,spell_cons,Frame.letters,ih]

private def auditZeroDegreeEq31 : (0 : ℤ) = ((-1 : ℤ)+1) := by decide

private theorem audit_cycle_reindex_terms31 {r s : ℤ} (e : r=s)
    (c : Walk.Cycle (Table.single U) r) {n : ℤ}
    (w : Walk (Table.single U) () ()) (h : w.deg+s=n) (h' : w.deg+r=n) :
    (cast (congrArg (Walk.Cycle (Table.single U)) e) c).terms w h = c.terms w h' := by
  subst s
  rfl

def auditZeroWalkForBar31 (c : Walk.Cycle (Table.single U) 0) :
    Walk.Cycle (Table.single U) ((-1 : ℤ)+1) :=
  cast (congrArg (Walk.Cycle (Table.single U)) auditZeroDegreeEq31) c

theorem audit_toBar_Taylor31 (c : Walk.Cycle (Table.single U) 0) :
    N.Taylor (toBar (p:=-1) N (auditZeroWalkForBar31 c)) = c.output () := by
  funext d x
  let w := mono (Table.single U) () d x
  have hw : w.deg+((-1 : ℤ)+1)=wt d := by
    dsimp only [w]
    rw [mono_degree]
    omega
  have hw₀ : w.deg+0=wt d := by
    dsimp only [w]
    rw [mono_degree,add_zero]
  apply N.injective (wt d)
  rw [N.Taylor_encode, ← audit_spell_literal_mono31 N d x]
  exact (toBar_reads (p:=-1) N (auditZeroWalkForBar31 c) w hw).symm.trans
    (congrArg (N.encode (wt d)) (audit_cycle_reindex_terms31 auditZeroDegreeEq31 c w hw hw₀))

theorem audit_toBar_eq_original_symbolAt31 (c : Walk.Cycle (Table.single U) 0) :
    toBar (p:=-1) N (auditZeroWalkForBar31 c) = MonoObject.symbolAt N c :=
  (MonoObject.symbol_unique N c (toBar (p:=-1) N (auditZeroWalkForBar31 c))).mpr
    (audit_toBar_Taylor31 N c)

#print axioms audit_spell_literal_mono31
#print axioms audit_toBar_Taylor31
#print axioms audit_toBar_eq_original_symbolAt31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
