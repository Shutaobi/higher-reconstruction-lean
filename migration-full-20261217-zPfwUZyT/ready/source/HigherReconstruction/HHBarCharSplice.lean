import HigherReconstruction.HHBarCharGaugeContract

/-! A connector for two adjacent finite lifts, inserting the
actual arrow a at their two meeting ends. No extra involution is
applied to b: the new interior arrow is suspended. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Splice
variable (D : RawDG k g)
set_option maxHeartbeats 900000

def Lrep : L k A →ₗ[k] Op k A where
  toFun a := left D a
  map_add' a b := LinearMap.ext (left_add D a b)
  map_smul' r a := LinearMap.ext (left_smul D r a)

def stitch (u : V k A) (b : L k A) : L k A →ₗ[k] Op k A :=
  (Lrep D |>.comp (D.mul b)).compr₂ (BarMarked.leftMul u)

def seams : V k A →ₗ[k] L k A →ₗ[k] L k A →ₗ[k] Op k A :=
  LinearMap.mk₂ k (stitch D)
    (fun u v b => by
      apply LinearMap.ext; intro a; apply LinearMap.ext; intro w
      change (u+v) * left D (D.mul b a) w = u * left D (D.mul b a) w + v * left D (D.mul b a) w
      rw [add_mul])
    (fun r u b => by
      apply LinearMap.ext; intro a; apply LinearMap.ext; intro w
      change (r • u) * left D (D.mul b a) w = r • (u * left D (D.mul b a) w)
      rw [smul_mul_assoc])
    (fun u b c => by
      apply LinearMap.ext; intro a; apply LinearMap.ext; intro w
      change u * left D (D.mul (b+c) a) w = u * left D (D.mul b a) w + u * left D (D.mul c a) w
      rw [map_add,LinearMap.add_apply,left_add,mul_add])
    (fun r u b => by
      apply LinearMap.ext; intro a; apply LinearMap.ext; intro w
      change u * left D (D.mul (r • b) a) w = r • (u * left D (D.mul b a) w)
      rw [map_smul,LinearMap.smul_apply,left_smul,mul_smul_comm])

def mix : V k A →ₗ[k] L k A →ₗ[k] Op k A := last (seams D)

theorem mix_last (u : V k A) (b a : L k A) (w : V k A) :
    mix D (u * letter b) a w = u * left D (D.mul b a) w := by
  rw [mix,last_letter]; rfl

theorem mix_cell (u : V k A) (b a c : L k A) (w : V k A) :
    mix D (u * letter b) a (letter c * w) = u * (letter (D.mul (D.mul b a) c) * w) := by
  rw [mix_last,left_apply]

@[simp] theorem mix_empty (a : L k A) (w : V k A) : mix D 1 a w = 0 := by
  rw [mix,last_one]; rfl

theorem mix_first (v : V k A) (a c : L k A) (w : V k A) :
    mix D v a (letter c * w) = right D (D.mul a c) v * w := by
  induction v using by_last with
  | zero => simp
  | add u v h j => simp only [map_add,LinearMap.add_apply,h,j,add_mul]
  | smul r u h => simp only [map_smul,LinearMap.smul_apply,h,smul_mul_assoc]
  | empty => simp
  | snoc u b => rw [mix_cell,right_apply,mul_assoc,D.assoc]

@[simp] theorem mix_end (v : V k A) (a : L k A) : mix D v a 1 = 0 := by
  induction v using by_last with
  | zero => simp
  | add u v h j => simp [h,j]
  | smul r u h => simp [h]
  | empty => simp
  | snoc u b => rw [mix_last,left_one,mul_zero]

#print axioms mix_first
#print axioms mix_cell
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
