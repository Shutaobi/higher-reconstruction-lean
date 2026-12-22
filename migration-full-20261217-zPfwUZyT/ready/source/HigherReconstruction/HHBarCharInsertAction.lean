import HigherReconstruction.HHBarCharSymbols

/-!
Precomposing the Taylor symbol by insertion of a strict cocycle
equals the Hochschild bracket in the opposite order. The equality
holds on representatives, not merely modulo boundaries.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Ordered
variable {D : RawDG k g} {s r : ℤ} {x y : L k A}
set_option maxHeartbeats 1100000


def insert (g : A → ℤ) (s : ℤ) (y : L k A) : Module.End k (Co k A) where
  toFun f := f.comp (put g s y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem insert_apply (f : Co k A) (y : L k A) (s : ℤ) :
    insert g s y f = f.comp (put g s y) := rfl

theorem insert_symbol (z : D.bar.cycles p) (hy : put g s y ∈ D.bar.cycles s) :
    insert g s y (symbol z) = symbol (D.bar.chainBracket p s z ⟨_,hy⟩) := by
  have hz : Form g p z.val := z.property.1
  apply LinearMap.ext
  intro v
  change corestrict (z.val (put g s y v)) = corestrict (comm p s z.val (put g s y) v)
  rw [comm,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    map_sub,map_smul,put_read,hz.counit_zero,zero_smul,smul_zero,sub_zero]

theorem insert_exact (hy : put g s y ∈ D.bar.cycles s) {f : Co k A}
    (hf : f ∈ exacts D p) : insert g s y f ∈ exacts D (p+s) := by
  obtain ⟨a,ha,h⟩ := hf
  change symbol a = f at h
  rw [← h,insert_symbol a hy]
  exact ⟨_,D.bar.chainBracket_boundary_left a ha ⟨_,hy⟩,rfl⟩

theorem chainAd_symbol (W : Prism.Odd D) (z : D.bar.cycles p) :
    symbol (D.bar.chainAd W.cycle p z) = -insert g 0 W.x (symbol z) := by
  have hz : Form g p z.val := z.property.1
  apply LinearMap.ext
  intro v
  change corestrict (comm 0 p (put g 0 W.x) z.val v) = -corestrict (z.val (put g 0 W.x v))
  rw [comm,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    zero_mul,sign_zero,one_smul,map_sub,put_read,hz.counit_zero,zero_smul,zero_sub]

theorem put_add (g : A → ℤ) (s : ℤ) (x y : L k A) :
    put g s (x+y) = put g s x + put g s y := by
  apply ext_word
  intro w
  rw [LinearMap.add_apply]
  induction w with
  | nil => rw [word_nil,put_one,put_one,put_one,map_add]
  | cons a w ih =>
    rw [put_cons,put_cons,put_cons,ih,map_add,mul_add,add_mul,smul_add]
    abel

theorem insert_add (g : A → ℤ) (s : ℤ) (x y : L k A) (f : Co k A) :
    insert g s (x+y) f = insert g s x f + insert g s y f := by
  rw [insert_apply,put_add,LinearMap.comp_add];rfl

theorem insert_zero (g : A → ℤ) (s : ℤ) (f : Co k A) : insert g s 0 f = 0 := by
  have e := insert_add g s 0 0 f
  rw [add_zero] at e
  exact (add_left_cancel ((add_zero _).trans e)).symm

#print axioms insert_exact
#print axioms chainAd_symbol
#print axioms insert_add
end Ordered
end HigherReconstruction.Characteristic.DiagonalBar
