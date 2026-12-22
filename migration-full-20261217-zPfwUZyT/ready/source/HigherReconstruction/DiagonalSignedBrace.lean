import HigherReconstruction.DiagonalSignedEndings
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


variable {N} {F : Co k A} {Y : D.bar.cycles q}
    {f : TermsAt (Table.single U) (p+1)}
    {g' : TermsAt (Table.single U) (q+1)}
    (j : Reads N f F) (l : Reads N g' (symbol Y))
include j l

theorem Reads.beginnings (v : Walk B y z) (w : Walk B x y)
    (e : v.deg+w.deg+(p+q+1)=n) :
    N.encode n (Walk.beginnings f g' v w e) =
      F (spell N v * Y.val (spell N w)) := by
  induction w with
  | nil =>
    rw [Walk.beginnings_nil,j.first l,spell_nil,empty_operator]
  | @cons i h r a w ih =>
    rw [Walk.beginnings_cons,map_add,j.first l,twist_as_sign (k:=k),map_smul,ih,
      spell_append,spell_cons,spell_cons,spell_nil,mul_one,cons_operator N Y,
      mul_add,map_add,mul_smul_comm,map_smul,mul_assoc]

theorem Reads.brace :
    Reads N (Walk.brace f g') (F.comp Y.val) := by
  intro x y n w e
  unfold Walk.brace
  rw [j.beginnings l,spell_nil,one_mul,LinearMap.comp_apply]

#print axioms Reads.beginnings
#print axioms Reads.brace

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
