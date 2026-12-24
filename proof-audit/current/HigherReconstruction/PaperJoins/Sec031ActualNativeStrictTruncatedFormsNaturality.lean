import HigherReconstruction.OddRoofDRRecognition

/-! The very strict native fixed-to-odd inclusion and fixed-to-even
restriction act on the actual filtration quotients before completion.
A degreewise polynomial differential-form pullback acts on the coefficient
factor of this tensor, so the two maps commute for every simplex dimension.
The full simplicial MC theorem itself is not asserted here. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.IntervalQuotient
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {j l : Side} {M : ℤ} {R : Module.End k (Arrays P)}
variable (D₀ : DRData P j l M R)

/-- Actual restriction of the original strict arrow to positive elements. -/
def strictNativePos31 (p : ℤ) : Pos P j M p →ₗ[k] Pos P l M p :=
  (R.comp (Pos P j M p).subtype).codRestrict _
    (fun x => (D₀.linear 1).preserves x.property)

theorem strictNativePos_val31 (p : ℤ) (x : Pos P j M p) :
    (strictNativePos31 D₀ p x).val = R x.val := rfl

/-- There is no choice of representatives in this actual quotient map. -/
def strictNativeTrunc31 (p : ℤ) (m : ℕ) : Trunc P j M p m →ₗ[k] Trunc P l M p m :=
  (layer P j M p m).mapQ (layer P l M p m) (strictNativePos31 D₀ p)
    (fun x hx => (D₀.linear ((m:ℤ)+1)).preserves
      (show x.val ∈ tail P j M ((m:ℤ)+1) p from hx))

theorem strictNative_cut31 (p : ℤ) (m : ℕ) (x : Pos P j M p) :
    strictNativeTrunc31 D₀ p m (cut P j M p m x) =
    cut P l M p m (strictNativePos31 D₀ p x) := rfl

theorem strictNative_d31 (p : ℤ) (m : ℕ) (x : Trunc P j M p m) :
    strictNativeTrunc31 D₀ (p+1) m (d P j M p m x) =
    d P l M p m (strictNativeTrunc31 D₀ p m x) := by
  obtain ⟨x,rfl⟩ := (layer P j M p m).mkQ_surjective x
  change strictNativeTrunc31 D₀ (p+1) m (d P j M p m (cut P j M p m x)) =
    d P l M p m (strictNativeTrunc31 D₀ p m (cut P j M p m x))
  simp only [cut_d,strictNative_cut31]
  apply congrArg (cut P l M (p+1) m)
  apply Subtype.ext
  exact ((D₀.linear 1).chain p x.val).symm

theorem strictNative_bracket31 (p q : ℤ) (m : ℕ) (x : Trunc P j M p m)
    (y : Trunc P j M q m) :
    strictNativeTrunc31 D₀ (p+q) m (b P j M p q m x y) =
    b P l M p q m (strictNativeTrunc31 D₀ p m x) (strictNativeTrunc31 D₀ q m y) := by
  obtain ⟨x,rfl⟩ := (layer P j M p m).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (layer P j M q m).mkQ_surjective y
  change strictNativeTrunc31 D₀ (p+q) m (b P j M p q m (cut P j M p m x) (cut P j M q m y)) =
    b P l M p q m (strictNativeTrunc31 D₀ p m (cut P j M p m x))
      (strictNativeTrunc31 D₀ q m (cut P j M q m y))
  simp only [cut_b,strictNative_cut31]
  apply congrArg (cut P l M (p+q) m)
  apply Subtype.ext
  simp only [strictNativePos_val31,B_val]
  exact D₀.brackets x.property y.property

abbrev dropNative31 (a : Side) (p : ℤ) {m n : ℕ} (h : m ≤ n) :
    Trunc P a M p n →ₗ[k] Trunc P a M p m :=
  Submodule.factor (layer_mono P (j:=a) (M:=M) (p:=p) h)

theorem strictNative_drop31 (p : ℤ) {m n : ℕ} (h : m ≤ n) (x : Trunc P j M p n) :
    dropNative31 (P:=P) (M:=M) l p h (strictNativeTrunc31 D₀ p n x) =
    strictNativeTrunc31 D₀ p m (dropNative31 (P:=P) (M:=M) j p h x) := by
  obtain ⟨x,rfl⟩ := (layer P j M p n).mkQ_surjective x
  rfl

section Forms
variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- First factor: the original native linear arrow. Second factor: any
actual pullback of homogeneous polynomial differential forms. -/
theorem strictNative_forms_natural31 (p : ℤ) (m : ℕ) (f : V →ₗ[k] W)
    (x : Trunc P j M p m ⊗[k] V) :
    f.lTensor (Trunc P l M p m) ((strictNativeTrunc31 D₀ p m).rTensor V x) =
    (strictNativeTrunc31 D₀ p m).rTensor W (f.lTensor (Trunc P j M p m) x) := by
  induction x with
  | zero => simp
  | tmul v w => simp only [LinearMap.rTensor_tmul,LinearMap.lTensor_tmul]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem strictNative_forms_drop31 (p : ℤ) {m n : ℕ} (h : m ≤ n)
    (x : Trunc P j M p n ⊗[k] V) :
    (dropNative31 (P:=P) (M:=M) l p h).rTensor V
      ((strictNativeTrunc31 D₀ p n).rTensor V x) =
    (strictNativeTrunc31 D₀ p m).rTensor V ((dropNative31 (P:=P) (M:=M) j p h).rTensor V x) := by
  induction x with
  | zero => simp
  | tmul v w => simp only [LinearMap.rTensor_tmul,strictNative_drop31]
  | add x y hx hy => simp only [map_add,hx,hy]

/-- For the actual filtration-compatible family of algebraic tensors, the
same native arrow gives a filtration-compatible family, for any coefficient
space of forms. No tensor/inverse-limit interchange is made. -/
theorem strictNative_forms_compatible31 (p : ℤ)
    (x : ∀ n, Trunc P j M p n ⊗[k] V)
    (compat : ∀ m n (h : m ≤ n),
      (dropNative31 (P:=P) (M:=M) j p h).rTensor V (x n) = x m) :
    ∀ m n (h : m ≤ n), (dropNative31 (P:=P) (M:=M) l p h).rTensor V
      ((strictNativeTrunc31 D₀ p n).rTensor V (x n)) =
      (strictNativeTrunc31 D₀ p m).rTensor V (x m) := by
  intro m n h
  rw [strictNative_forms_drop31 D₀ p h,compat m n h]

/-- Explicitly use the two literal original DR arrows, not a substitute
linear morphism chosen for each form degree. -/
theorem inclusionNative_forms_natural31 (P : Palette k I) (M p : ℤ) (m : ℕ)
    (f : V →ₗ[k] W) (x : Trunc P .fixed M p m ⊗[k] V) :
    f.lTensor (Trunc P .odd M p m)
      ((strictNativeTrunc31 (inclusion_DR P M) p m).rTensor V x) =
      (strictNativeTrunc31 (inclusion_DR P M) p m).rTensor W
        (f.lTensor (Trunc P .fixed M p m) x) :=
  strictNative_forms_natural31 (inclusion_DR P M) p m f x

theorem literalNative_forms_natural31 (P : Palette k I) (M p : ℤ) (m : ℕ)
    (f : V →ₗ[k] W) (x : Trunc P .fixed M p m ⊗[k] V) :
    f.lTensor (Trunc P .even M p m)
      ((strictNativeTrunc31 (literal_DR P M) p m).rTensor V x) =
      (strictNativeTrunc31 (literal_DR P M) p m).rTensor W
        (f.lTensor (Trunc P .fixed M p m) x) :=
  strictNative_forms_natural31 (literal_DR P M) p m f x

end Forms

open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR

/-- The actual Ω₀ tensor chosen by the existing vertex dictionary is carried
to the actual Ω₀ tensor of the original native R-image, at every cutoff. -/
theorem strictNative_zeroSimplex_tensor31 (x : Pos P j M 1) (m : ℕ) :
    (strictNativeTrunc31 D₀ 1 m).rTensor k ((Hochschild.chart P j M x).val m) =
      (Hochschild.chart P l M (strictNativePos31 D₀ 1 x)).val m := by
  apply (TensorProduct.rid k (Trunc P l M 1 m)).injective
  rw [CompletedInterval.right_natural,Hochschild.chart_at,Hochschild.chart_at,strictNative_cut31]

/-- At Ω₁ the existing coefficient dictionary sees exactly the same strict
native truncation map on every polynomial coefficient. -/
theorem strictNative_oneSimplex_coeff31 (p : ℤ) (m n : ℕ)
    (x : Trunc P j M p m ⊗[k] Polynomial k) :
    CompletedInterval.expand k (Trunc P l M p m)
      ((strictNativeTrunc31 D₀ p m).rTensor (Polynomial k) x) n =
    strictNativeTrunc31 D₀ p m (CompletedInterval.expand k (Trunc P j M p m) x n) :=
  CompletedInterval.natural (strictNativeTrunc31 D₀ p m) x n

#print axioms strictNative_zeroSimplex_tensor31
#print axioms strictNative_oneSimplex_coeff31
#print axioms strictNative_d31
#print axioms strictNative_bracket31
#print axioms strictNative_forms_natural31
#print axioms strictNative_forms_compatible31
#print axioms inclusionNative_forms_natural31
#print axioms literalNative_forms_natural31
end HigherReconstruction.OddRoof.Taylor.Prism.IntervalQuotient
end
