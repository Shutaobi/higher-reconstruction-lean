import HigherReconstruction.DiagonalStrictTransport
import HigherReconstruction.HHBarCharStrict

/-! # A degree zero unary coefficient on the suspended tensor coalgebra -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalBar
variable {k A : Type*} [Field k] {g : A → ℤ} {p q : ℤ}
    {D : RawDG k g}
namespace Corrected
variable (a : L k A →ₗ[k] L k A)

def single : List A → L k A
  | [i] => a (letter₀ k i)
  | _ => 0

def unary (g : A → ℤ) (a : L k A →ₗ[k] L k A) := pack g 0 (single a)

def Preserves (g : A → ℤ) (a : L k A →ₗ[k] L k A) :=
  ∀ {p : ℤ} {x}, Grade g p x → Grade g p (a x)

theorem unary_form (ha : Preserves g a) : Form g 0 (unary g a) := by
  apply pack_form
  intro w i hi
  match w with
  | [] | _::_::_ => simp [single] at hi
  | [j] => simpa [degree] using ha (atom_grade g j) i hi

theorem unary_read (g : A → ℤ) (v : V k A) :
    corestrict (unary g a v) = a (corestrict v) := by
  have e : corestrict.comp (unary g a) = a.comp corestrict := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← show read (unary g a) w = corestrict (unary g a (word w)) from rfl,
      unary,pack_read,corestrict_word]
    match w with
    | [] | _::_::_ => exact (map_zero a).symm
    | [_] => rfl
  exact LinearMap.congr_fun e v

theorem remove_null (g : A → ℤ) (p : ℤ) : put (k:=k) g p 0 = 0 := by
  apply ext_word
  intro w
  induction w with
  | nil => rw [word_nil,put_one,map_zero,LinearMap.zero_apply]
  | cons i w ih => rw [put_cons,ih,LinearMap.zero_apply,map_zero,zero_mul,mul_zero,smul_zero,zero_add,
      LinearMap.zero_apply]

theorem unary_marked (g : A → ℤ) :
    unary g a = marked LinearMap.id (signOp g 0) (single a) := by
  rw [unary,pack,show single a [] = 0 from rfl,remove_null,zero_add]

theorem unary_zero (g : A → ℤ) : unary g a 1 = 0 := by
  rw [unary_marked,← word_nil,marked_word]
  rfl

theorem unary_one (g : A → ℤ) (i : A) :
    unary g a (word [i]) = letter (a (letter₀ k i)) := by
  rw [unary_marked,marked_word,show insertionSites [i] = [([],[i],[])] from rfl]
  simp [markAt,single,word_nil,signOp_one]

theorem unary_two (g : A → ℤ) (i j : A) :
    unary g a (word [i,j]) =
      letter (a (letter₀ k i)) * word [j] + word [i] * letter (a (letter₀ k j)) := by
  rw [unary_marked,marked_word,
    show insertionSites [i,j] = [([],[i],[j]),([],[i,j],[]),([i],[j],[])] from rfl]
  simp [markAt,single,word_nil,signOp_one,signOp_word,sign_zero]

#print axioms unary_form
#print axioms unary_read
#print axioms unary_two
end Corrected
end HigherReconstruction.Characteristic
end
