import HigherReconstruction.DiagonalSignedMono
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

def project : Op k A := letter.comp corestrict

theorem project_first (a : L k A) (v : V k A) :
    TensorProduct.map project LinearMap.id (deconcat (letter a * v)) =
      letter a ⊗ₜ[k] v := by
  have h : TensorProduct.map (project (k:=k) (A:=A)) (LinearMap.id : Op k A) =
      (TensorProduct.map letter LinearMap.id).comp (TensorProduct.map corestrict LinearMap.id) := by
    rw [← TensorProduct.map_comp, LinearMap.id_comp]; rfl
  rw [h,LinearMap.comp_apply,cut_first,TensorProduct.map_tmul,LinearMap.id_apply]

def join : V k A ⊗[k] V k A →ₗ[k] V k A := TensorProduct.lift (LinearMap.mul k (V k A))

theorem join_eval (v w : V k A) : join (v ⊗ₜ[k] w) = v*w := rfl

theorem reassemble (v : V k A) :
    join (TensorProduct.map project LinearMap.id (deconcat v)) =
      v - counit k A v • (1 : V k A) := by
  induction v using by_first with
  | zero => simp
  | add u v ih jh => rw [map_add,map_add,map_add,map_add,add_smul,ih,jh]; abel
  | smul a v h =>
    rw [map_smul,map_smul,map_smul,map_smul,h,smul_sub,smul_eq_mul a (counit _ _ v),mul_smul]
  | empty =>
    rw [deconcat_one,TensorProduct.map_tmul,join_eval,project,LinearMap.comp_apply,core_one,
      map_zero,zero_mul,map_one,one_smul,sub_self]
  | cons a v => rw [project_first,join_eval,map_mul,counit_letter,zero_mul,zero_smul,sub_zero]

theorem project_sign (g : A → ℤ) (p : ℤ) :
    project.comp (signOp (k:=k) g p) = (signOp g p).comp project := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,signOp_word,map_smul,project,
    LinearMap.comp_apply,corestrict_word]
  cases w with
  | nil => simp
  | cons i w =>
    cases w with
    | cons j w => simp
    | nil =>
      change koszulSign k (p * degree g [i]) • letter (letter₀ k i) = signOp g p (letter (letter₀ k i))
      rw [letter₀,letter_single,one_smul,signOp_word]

#print axioms reassemble
#print axioms project_sign

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
