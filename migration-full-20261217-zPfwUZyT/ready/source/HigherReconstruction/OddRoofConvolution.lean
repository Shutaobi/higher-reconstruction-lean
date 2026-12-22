import HigherReconstruction.OddRoofLinear

/-! Explicit deconcatenation calculation of a homotopy for a graded-inner
involution. Work on the full nonreduced tensor coalgebra; in particular
the empty input survives multiplication by either counital cochain. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Twist
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
  HigherReconstruction.Characteristic HigherReconstruction.Characteristic.DiagonalBar
open scoped TensorProduct
variable {k A : Type*} [Field k] {g e : A → ℤ} {p : ℤ}
set_option maxHeartbeats 800000

abbrev Fn (k A : Type*) [Field k] := DiagonalBar.Co k A
abbrev EndV (k A : Type*) [Field k] := Characteristic.Op k A

def empty (x : L k A) : Fn k A := (counit k A).toLinearMap.smulRight x

theorem empty_apply (x : L k A) (v : V k A) : empty x v = counit k A v • x := rfl

theorem empty_left (x : L k A) (v : V k A) :
    TensorProduct.map (empty x) LinearMap.id (deconcat v) = x ⊗ₜ[k] v := by
  induction v using by_first with
  | zero => simp
  | add a b h j => simp only [map_add,h,j,TensorProduct.tmul_add]
  | smul r v h => simp only [map_smul,h,TensorProduct.tmul_smul]
  | empty => rw [deconcat_one,TensorProduct.map_tmul,empty_apply,map_one (counit k A),one_smul]; rfl
  | cons a w =>
    have h : (empty x).comp (LinearMap.mul k (V k A) (letter a)) = 0 := by
      apply LinearMap.ext
      intro y
      rw [LinearMap.comp_apply,LinearMap.mul_apply',empty_apply,map_mul,counit_letter,
        zero_mul,zero_smul,LinearMap.zero_apply]
    rw [deconcat_letter_mul,map_add,TensorProduct.map_tmul,empty_apply,map_one (counit k A),one_smul,
      ← LinearMap.comp_apply (TensorProduct.map _ _) (TensorProduct.map _ _) (deconcat w),
      ← TensorProduct.map_comp,h,TensorProduct.map_zero_left,LinearMap.zero_apply,add_zero]
    rfl

theorem empty_right (x : L k A) (v : V k A) :
    TensorProduct.map LinearMap.id (empty x) (deconcat v) = v ⊗ₜ[k] x := by
  induction v using by_last with
  | zero => simp
  | add a b h j => simp only [map_add,h,j,TensorProduct.add_tmul]
  | smul r v h => simp only [map_smul,h,TensorProduct.smul_tmul']
  | empty => rw [deconcat_one,TensorProduct.map_tmul,empty_apply,map_one (counit k A),one_smul]; rfl
  | snoc w a =>
    have h : (empty x).comp (BarMarked.rightMul (letter a)) = 0 := by
      apply LinearMap.ext
      intro y
      rw [LinearMap.comp_apply,rightMul_apply,empty_apply,map_mul,counit_letter,
        mul_zero,zero_smul,LinearMap.zero_apply]
    rw [deconcat_snoc,map_add,TensorProduct.map_tmul,empty_apply,map_one (counit k A),one_smul,
      ← LinearMap.comp_apply (TensorProduct.map _ _) (TensorProduct.map _ _) (deconcat w),
      ← TensorProduct.map_comp,h,TensorProduct.map_zero_right,LinearMap.zero_apply,add_zero]
    rfl

variable (D : RawDG k g)

theorem conv_empty_left (x : L k A) (f : Fn k A) (v : V k A) :
    conv D (empty x) f v = D.mul x (f v) := by
  have h : TensorProduct.map (empty x) f =
      (TensorProduct.map LinearMap.id f).comp (TensorProduct.map (empty x) LinearMap.id) := by
    rw [← TensorProduct.map_comp,LinearMap.comp_id,LinearMap.id_comp]
  rw [conv,LinearMap.comp_apply,LinearMap.comp_apply,h,LinearMap.comp_apply,empty_left,
    TensorProduct.map_tmul,TensorProduct.lift.tmul]
  rfl

theorem conv_empty_right (x : L k A) (f : Fn k A) (v : V k A) :
    conv D f (empty x) v = D.mul (f v) x := by
  have h : TensorProduct.map f (empty x) =
      (TensorProduct.map f LinearMap.id).comp (TensorProduct.map LinearMap.id (empty x)) := by
    rw [← TensorProduct.map_comp,LinearMap.comp_id,LinearMap.id_comp]
  rw [conv,LinearMap.comp_apply,LinearMap.comp_apply,h,LinearMap.comp_apply,empty_right,
    TensorProduct.map_tmul,TensorProduct.lift.tmul]
  rfl

theorem put_empty (e : A → ℤ) (x : L k A) :
    corestrict.comp (put e 1 x) = empty x := by
  apply LinearMap.ext
  intro v
  exact put_read e 1 x v

theorem empty_map (a : Module.End k (L k A)) (x : L k A) :
    a.comp (empty x) = empty (a x) := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply,empty_apply,map_smul,empty_apply]

def eps (f : Taylor.Co k A) : Fn k A :=
  corestrict.comp (pack (fun _ => 0) 0 f)

theorem eps_word (f : Taylor.Co k A) (w : List A) : eps f (word w) = f w :=
  core_word _ _ f w

theorem eps_eq (g : A → ℤ) (p : ℤ) (f : Taylor.Co k A) :
    eps f = corestrict.comp (pack g p f) := by
  apply HHBarMap.ext_word
  intro w
  rw [eps_word,LinearMap.comp_apply,core_word]

theorem eps_inj : Function.Injective (eps (k:=k) (A:=A)) := by
  intro f h eq
  funext w
  rw [← eps_word f,eq,eps_word]

/-- The signed Hochschild differential in its two-outer-face form. -/
def boundary (p : ℤ) (f : Fn k A) (v : V k A) : L k A :=
  -conv D ((θ g 1).comp f) corestrict v -
    koszulSign k p • conv D ((θ g (p+1)).comp corestrict) f v -
    koszulSign k p • f (D.b v)

theorem eps_δ (zero : D.d = 0) {f : Taylor.Co k A} (hf : ArrayGraded g p f) (v : V k A) :
    eps (δ D p f) v = boundary D p (eps f) v := by
  have h : eps (δ D p f) = corestrict.comp (D.bar.diff p (pack g p f)) := by
    apply HHBarMap.ext_word
    intro w
    rw [eps_word]
    rfl
  rw [h,LinearMap.comp_apply,AlgebraBar.diff_eq,LinearMap.sub_apply,LinearMap.smul_apply,
    map_sub,map_smul,LinearMap.comp_apply,LinearMap.comp_apply]
  change D.project (pack g p f v) - koszulSign k p • corestrict (pack g p f (D.b v)) = _
  rw [project_formula,zero,LinearMap.zero_apply,neg_zero,zero_sub,conv_relative D (pack_form hf),
    charge,conv_scale,LinearMap.smul_apply,neg_add,← sub_eq_add_neg,boundary,eps_eq g p]
  rfl

#print axioms conv_empty_left
#print axioms conv_empty_right
#print axioms eps_δ
end HigherReconstruction.OddRoof.Taylor.Twist
