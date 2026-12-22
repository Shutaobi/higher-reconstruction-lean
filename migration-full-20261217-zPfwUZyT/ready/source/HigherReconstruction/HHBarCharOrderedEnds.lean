import HigherReconstruction.HHBarCharOrderedProduct
import HigherReconstruction.HHBarCharInsertAction
import HigherReconstruction.HHBarCharConvUnit
import HigherReconstruction.HHBarCharLeftAction

/-! Explicit computation of the two extra faces cut between x and y. -/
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


theorem charge_shift (p s : ℤ) :
    ((θ (k:=k) g p).comp corestrict).comp (signOp g s) =
      koszulSign k s • ((θ g (p+s)).comp corestrict) := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    signOp_word,map_smul,map_smul,corestrict_word]
  cases w with
  | nil => simp
  | cons i w =>
    cases w with
    | cons j w => simp
    | nil =>
      change koszulSign k (s*degree g [i]) • θ g p (letter₀ k i) =
        koszulSign k s • θ g (p+s) (letter₀ k i)
      rw [theta_grade _ (atom_grade g i),theta_grade _ (atom_grade g i),
        smul_smul,smul_smul,← koszulSign_add,← koszulSign_add,
        show degree g [i]=g i by simp [degree],
        show s+(p+s)*(g i+1)=s*g i+p*(g i+1)+2*s by ring,sign_even]

theorem sign_counit (s : ℤ) (v : V k A) :
    counit k A (signOp g s v) = counit k A v :=
  LinearMap.congr_fun (parity_counital (k:=k) (fun i => s*g i)) v

theorem front_pair (D : RawDG k g) (x y : L k A) (s p : ℤ) (f : Co k A) (v : V k A) :
    conv D ((θ g (p+1)).comp corestrict) f (pair g x y s v) =
      koszulSign k s • conv D ((θ g (p+s+1)).comp corestrict) (f.comp (pair g x y s)) v +
      D.mul (θ g (p+1) x) (insert g s y f v) := by
  have h : ∀ w, (((θ g (p+1)).comp corestrict).comp
      ((put g 0 x).comp (signOp g s))) w = counit k A w • θ g (p+1) x := by
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,put_read,
      sign_counit,map_smul]
  rw [conv_pair,LinearMap.comp_assoc,pair_core,LinearMap.comp_zero,conv_zero_left,
    LinearMap.zero_apply,zero_add,charge_shift,conv_scale,LinearMap.smul_apply,
    conv_empty_left D _ h,show p+1+s=p+s+1 by omega]
  rfl

theorem travel (hy : put g s y ∈ D.bar.cycles s) {f : Co k A} (hf : Weight g p f)
    (v : V k A) :
    D.mul (θ g 1 (f (signOp g s v))) y =
      koszulSign k ((p+1)*s) • D.mul y (f v) := by
  induction v using word_ind with
  | zero => simp
  | add a b h j =>
    simp only [map_add,LinearMap.add_apply,h,j,smul_add]
  | smul r w h =>
    simp only [map_smul,LinearMap.smul_apply,h]
    rw [smul_comm]
  | basis w =>
    rw [signOp_word,map_smul,map_smul,map_smul,LinearMap.smul_apply,central hy,
      theta_grade _ (hf _),theta_grade _ (hf _),map_smul,LinearMap.smul_apply,
      map_smul,LinearMap.smul_apply,smul_smul,smul_smul,← koszulSign_add,← koszulSign_add,
      show (p+1)*s+(s+1)*(degree g w+p+1)=s*degree g w+1*(degree g w+p+1)+2*((p+1)*s) by ring,
      sign_even]

theorem back_pair (hx : put g 0 x ∈ D.bar.cycles 0) (hy : put g s y ∈ D.bar.cycles s)
    (z : D.bar.cycles p) (v : V k A) :
    conv D ((θ g 1).comp (symbol z)) corestrict (pair g x y s v) =
      conv D ((θ g 1).comp ((symbol z).comp (pair g x y s))) corestrict v +
      koszulSign k ((p+1)*s) • D.mul y (insert g 0 x (symbol z) v) := by
  have f : Weight g p (insert g 0 x (symbol z)) := by
    rw [insert_symbol z hx]
    have h : Form g (p+0) (D.bar.chainBracket p 0 z ⟨_,hx⟩).val :=
      (D.bar.chainBracket p 0 z ⟨_,hx⟩).property.1
    intro w a ha
    exact (h.read_grade w a ha).trans (by rw [add_zero])
  have e : ∀ w, (corestrict.comp (put g s y)) w = counit k A w • y := put_read _ _ _
  rw [conv_pair,pair_core,conv_zero_right,LinearMap.zero_apply,add_zero,LinearMap.comp_assoc,
    conv_empty_right D _ e,← travel hy f]
  rfl

#print axioms front_pair
#print axioms back_pair
end Ordered
end HigherReconstruction.Characteristic.DiagonalBar
