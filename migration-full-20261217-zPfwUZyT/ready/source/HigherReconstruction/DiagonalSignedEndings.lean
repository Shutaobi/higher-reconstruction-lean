import HigherReconstruction.DiagonalSignedFocus
import HigherReconstruction.DiagonalSignedInsert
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

variable {N} {F G : Co k A}
    {f : TermsAt (Table.single U) (p+1)}
    {g' : TermsAt (Table.single U) (q+1)}
    (j : Reads N f F) (l : Reads N g' G)

include j l in
theorem Reads.endings (v : Walk B m z) (u : Walk B y m) (w : Walk B x y)
    (e : v.deg+u.deg+w.deg+(p+q+1)=n) :
    N.encode n (Walk.endings f g' v u w e) =
      F (spell N v * focus G (spell N u) (spell N w)) := by
  induction w with
  | nil =>
    rw [Walk.endings_nil,j.slot,l _ _,spell_nil,mul_one,focus_empty]
  | cons a w ih =>
    rw [Walk.endings_cons,map_add,j.slot,l _ _,ih,spell_append,spell_cons,
      spell_cons,spell_nil,mul_one,focus_next,mul_add,map_add]

include j l in
theorem Reads.first (v : Walk B y z) (w : Walk B x y)
    (e : v.deg+0+w.deg+(p+q+1)=n) :
    N.encode n (Walk.endings f g' v (.nil _) w e) =
      F (spell N v * window G (spell N w)) := by
  rw [j.endings l,spell_nil,focus_start]

#print axioms Reads.endings
#print axioms Reads.first

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
