import HigherReconstruction.DiagonalSignedPeel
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

open scoped TensorProduct

/-- Insert at the first position, allowing a block of every length
from zero to the full word. -/
def window (F : Co k A) : Op k A :=
  join.comp ((TensorProduct.map (letter.comp F) LinearMap.id).comp deconcat)

variable (Y : D.bar.cycles q)

theorem split_operator (v : V k A) :
    Y.val v = window (symbol Y) v + join (TensorProduct.map (signOp g q) Y.val
        (TensorProduct.map project LinearMap.id (deconcat v))) := by
  have h : Form g q Y.val := Y.property.1
  have w := reassemble (Y.val v)
  rw [h.counit_zero,zero_smul,sub_zero,h.2.apply] at w
  refine w.symm.trans ?_
  simp only [map_add]
  congr 1
  · rw [← LinearMap.comp_apply (TensorProduct.map project _) (TensorProduct.map Y.val _),
       ← TensorProduct.map_comp,LinearMap.id_comp];rfl
  · rw [← LinearMap.comp_apply (TensorProduct.map project _)
            (TensorProduct.map (signOp g q) _),
        ← LinearMap.comp_apply (TensorProduct.map (signOp g q) _)
            (TensorProduct.map project _),
        ← TensorProduct.map_comp,← TensorProduct.map_comp,project_sign,
        LinearMap.id_comp,LinearMap.comp_id]

theorem empty_operator : Y.val 1 = window (symbol Y) 1 := by
  rw [split_operator,deconcat_one,TensorProduct.map_tmul,project,LinearMap.comp_apply,
      core_one,map_zero,TensorProduct.zero_tmul,map_zero,map_zero,add_zero]

theorem cons_operator (a : U.c.X r) (v : V k A) :
    Y.val (letter (N.encode r a) * v) = window (symbol Y) (letter (N.encode r a) * v) +
      koszulSign k (q*(r-1)) • (letter (N.encode r a) * Y.val v) := by
  rw [split_operator,project_first,TensorProduct.map_tmul,join_eval,
    signOp_grade q (letter_grade (N.grade a)),smul_mul_assoc]

#print axioms split_operator
#print axioms empty_operator
#print axioms cons_operator

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
