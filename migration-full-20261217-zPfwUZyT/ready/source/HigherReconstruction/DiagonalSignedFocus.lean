import HigherReconstruction.DiagonalSignedWindow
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

variable (F : Co k A)

def focus (u : V k A) : Op k A := window (F.comp (LinearMap.mul k _ u))

theorem focus_start : focus F 1 = window F := by
  rw [focus,show (LinearMap.mul k (V k A) 1) = LinearMap.id by
    apply LinearMap.ext;intro w; rw [LinearMap.mul_apply',one_mul,LinearMap.id_apply],LinearMap.comp_id]

theorem focus_empty (u : V k A) : focus F u 1 = letter (F u) := by
  rw [focus,window,LinearMap.comp_apply,LinearMap.comp_apply,deconcat_one,
    TensorProduct.map_tmul,join_eval,LinearMap.id_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,LinearMap.mul_apply',mul_one,mul_one]

theorem focus_next (u : V k A) (a : L k A) (v : V k A) :
    focus F u (letter a * v) =
      letter (F u) * (letter a * v) + focus F (u * letter a) v := by
  rw [focus,window,LinearMap.comp_apply,LinearMap.comp_apply,deconcat_letter_mul,
    map_add,map_add,TensorProduct.map_tmul,join_eval,LinearMap.id_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,LinearMap.mul_apply',mul_one,
    ← LinearMap.comp_apply (TensorProduct.map (letter.comp _) _)
        (TensorProduct.map (LinearMap.mul _ _ _) _),← TensorProduct.map_comp,
    LinearMap.id_comp,LinearMap.comp_assoc,LinearMap.comp_assoc]
  have h : (LinearMap.mul k _ u).comp (LinearMap.mul k _ (letter a)) =
      LinearMap.mul k _ (u * letter a) := by
    apply LinearMap.ext
    intro t
    rw [LinearMap.comp_apply,LinearMap.mul_apply',LinearMap.mul_apply',
        LinearMap.mul_apply',mul_assoc]
  rw [h];rfl

#print axioms focus_next

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
