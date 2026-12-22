import HigherReconstruction.HHBarCharOrdered

/-! The sole new cut of an ordered double insertion passes
between the two distinguished letters. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Ordered
variable {D : RawDG k g} {s r : ℤ}
variable (g : A → ℤ) (x y : L k A) (s : ℤ)
set_option maxHeartbeats 950000


def cross : Module.End k (Biwords k A) :=
  TensorProduct.map ((put g 0 x).comp (signOp g s)) (put g s y)

def flags : Module.End k (Biwords k A) :=
  twice g s (pair g x y s) + cross g x y s

theorem flags_prepend (a : A) (t : Biwords k A) :
    flags g x y s (front (word [a]) t) =
      front (letter x) (twice g s (put g s y) (front (word [a]) t)) +
      koszulSign k (s*g a) • front (word [a]) (flags g x y s t) := by
  have e : (flags g x y s).comp (front (word [a])) =
      (front (letter x)).comp ((twice g s (put g s y)).comp (front (word [a]))) +
      koszulSign k (s*g a) • (front (word [a])).comp (flags g x y s) := by
    apply TensorProduct.ext'
    intro u v
    simp only [flags,cross,twice,front,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.mul_apply',pair_prepend,sign_prepend,
      put_prepend,zero_mul,sign_zero,one_smul,TensorProduct.add_tmul,TensorProduct.smul_tmul',
      map_add,smul_add,map_smul,mul_add,mul_smul_comm]
    abel
  exact LinearMap.congr_fun e t

theorem pair_cut : deconcat.comp (pair g x y s) = (flags g x y s).comp deconcat := by
  apply ext_word
  intro w
  change deconcat (pair g x y s (word w)) = flags g x y s (deconcat (word w))
  induction w with
  | nil =>
    rw [word_nil,pair_one,deconcat_letter_mul,deconcat_letter,deconcat_one]
    simp only [flags,cross,twice,LinearMap.add_apply,LinearMap.comp_apply,
      TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.mul_apply',pair_one,put_one,
      signOp_one,map_add,mul_one]
    abel
  | cons a w h =>
    have eq : word (k:=k) (a::w) = word [a] * word w := word_append [a] w
    have e : deconcat (put g s y (word [a] * word w)) =
        twice g s (put g s y) (deconcat (word [a] * word w)) := (put_relative g s y).apply _
    rw [eq,pair_prepend,map_add,map_smul,deconcat_letter_mul,e,deconcat_cons,deconcat_cons,h,
      map_add,map_add,map_add,flags_prepend]
    simp only [flags,cross,twice,front,LinearMap.add_apply,LinearMap.comp_apply,
      TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.mul_apply',pair_one,put_one,
      signOp_one,map_add,mul_one,pair_prepend,TensorProduct.tmul_add,TensorProduct.tmul_smul,
      smul_add]
    abel

#print axioms flags_prepend
#print axioms pair_cut
end Ordered
end HigherReconstruction.Characteristic.DiagonalBar
