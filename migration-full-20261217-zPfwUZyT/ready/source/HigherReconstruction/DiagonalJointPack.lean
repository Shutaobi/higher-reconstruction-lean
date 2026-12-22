import HigherReconstruction.DiagonalJointLeading

/-! # Lifting an arbitrary homogeneous operator by corestriction -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
namespace Arity
variable {n m : ℕ} {D E G F : Words k A →ₗ[k] Words k B}

variable {x y : Op k A}

def Shift (g : A → ℤ) (h : B → ℤ) (p : ℤ) (f : Words k A →ₗ[k] Words k B) : Prop :=
  ∀ {i : ℤ} {v}, v ∈ Homogeneous k g i → f v ∈ Homogeneous k h (i+p)

def lift (g : A → ℤ) (p : ℤ) (x : Op k A) := pack g p (read x)

theorem lift_form (e : Shift g g p x) : Form g p (lift g p x) := by
  apply pack_form
  intro w a ha
  have nz := Finsupp.mem_support_iff.mp ha
  rw [read,corestrict_coeff,coeff_eval] at nz
  have eq : degree g [a] = degree g w+p :=
    (Finsupp.mem_supported k _).mp (e (word_grade g w)) (Finsupp.mem_support_iff.mpr nz)
  simpa [degree] using eq

theorem lift_read (g : A → ℤ) (p : ℤ) (x : Op k A) (v : Words k A) :
    corestrict (lift g p x v) = corestrict (x v) := by
  have e : corestrict.comp (lift g p x) = corestrict.comp x := by
    apply ext_word
    intro w
    exact congrFun (pack_read g p (read x)) w
  exact LinearMap.congr_fun e v

theorem lift_fil (e : Shift g g p x) (v : Fil n x) : Fil n (lift g p x) := by
  apply form_detected (lift_form e)
  intro w hw
  rw [LinearMap.comp_apply,lift_read,v w hw,map_zero]

theorem lift_first (e : Shift g g p x) (v : Fil n x)
    {u : Words k A} (hu : u ∈ Short k A (n+1)) (r : letter (corestrict (x u)) = x u) :
    lift g p x u = x u := by
  rw [← form_leading (lift_form e) (lift_fil e v) hu,lift_read,r]

theorem lift_compatible (e : Shift g g p x) (v : Fil n x)
    (a : ∀ u ∈ Short k A (n+1), letter (corestrict (x u)) = x u) :
    Fil (n+1) (lift g p x - x) := by
  intro w hw
  rw [LinearMap.sub_apply,lift_first e v (word_short w hw) (a _ (word_short w hw)),sub_self]

#print axioms lift_form
#print axioms lift_fil
#print axioms lift_first
end Arity
end HigherReconstruction.Characteristic
end
