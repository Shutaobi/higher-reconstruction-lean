import HigherReconstruction.PaperJoins.Sec031ActualAllSideDROps
import HigherReconstruction.PaperJoins.Sec031ActualNativeStrictGradedTensorKoszul

/-! Apply the same original R to all completed homogeneous form tensors,
not to a selected representative and not only to polynomial intervals.
The native differential and shifted bracket commute before any MC
equations are imposed. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.IntervalQuotient
open scoped TensorProduct
section GenericBinary
variable {k : Type} [Field k]
variable {A B C A' B' C' : Type}
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup A'] [Module k A']
  [AddCommGroup B'] [Module k B'] [AddCommGroup C'] [Module k C']

private theorem originalBinaryTensorNatural31 (n : ℕ) (q e f : ℤ)
    (R₁ : A →ₗ[k] A') (R₂ : B →ₗ[k] B') (R₃ : C →ₗ[k] C')
    (F : A →ₗ[k] B →ₗ[k] C) (F' : A' →ₗ[k] B' →ₗ[k] C')
    (compat : ∀ a b, R₃ (F a b) = F' (R₁ a) (R₂ b))
    (x : A ⊗[k] ↥(piece k n e)) (y : B ⊗[k] ↥(piece k n f)) :
    R₃.rTensor (Forms k n) (HRForms.binary n q e f F x y) =
      HRForms.binary n q e f F' (R₁.rTensor (piece k n e) x)
        (R₂.rTensor (piece k n f) y) := by
  induction x with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul v a =>
    induction y with
    | zero => simp
    | add c d hc hd => simp only [map_add,hc,hd]
    | tmul w b =>
      rw [HRForms.binary_pure,map_smul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul,HRForms.binary_pure,compat]
end GenericBinary

variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {j l : Side} {M : ℤ} {R : Module.End k (Arrays P)}
variable (D₀ : DRData P j l M R)

def actualSideFormMap31 (d : ℤ) (U : Type) [AddCommGroup U] [Module k U] :
    (actualSideTower31 P j M d).Limit U →ₗ[k] (actualSideTower31 P l M d).Limit U where
  toFun x := ⟨fun m => (strictNativeTrunc31 D₀ d m).rTensor U (x.val m),
    strictNative_forms_compatible31 D₀ d x.val x.property⟩
  map_add' x y := Subtype.ext (funext fun m => map_add ((strictNativeTrunc31 D₀ d m).rTensor U) (x.val m) (y.val m))
  map_smul' a x := Subtype.ext (funext fun m => map_smul ((strictNativeTrunc31 D₀ d m).rTensor U) a (x.val m))

theorem actualSideFormMap_at31 (d : ℤ) {U : Type} [AddCommGroup U] [Module k U]
    (x : (actualSideTower31 P j M d).Limit U) (m : ℕ) :
    (actualSideFormMap31 D₀ d U x).val m = (strictNativeTrunc31 D₀ d m).rTensor U (x.val m) := rfl

theorem actualSideFormMap_change31 (d : ℤ) {U V : Type}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (f : U →ₗ[k] V) (x : (actualSideTower31 P j M d).Limit U) :
    actualSideFormMap31 D₀ d V
        (changeForm (actualSideTower31 P j M d).G (actualSideTower31 P j M d).down f x) =
      changeForm (actualSideTower31 P l M d).G (actualSideTower31 P l M d).down f
        (actualSideFormMap31 D₀ d U x) := by
  apply Subtype.ext
  funext m
  rw [actualSideFormMap_at31,changeForm_at,changeForm_at,actualSideFormMap_at31]
  exact (strictNative_forms_natural31 D₀ d m f (x.val m)).symm

theorem actualSide_dTensor31 (d : ℤ) (m : ℕ) {U : Type} [AddCommGroup U] [Module k U]
    (x : Trunc P j M d m ⊗[k] U) :
    (strictNativeTrunc31 D₀ (d+1) m).rTensor U ((IntervalQuotient.d P j M d m).rTensor U x) =
      (IntervalQuotient.d P l M d m).rTensor U ((strictNativeTrunc31 D₀ d m).rTensor U x) := by
  induction x with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul v u => simp only [LinearMap.rTensor_tmul,strictNative_d31]

theorem actualSide_binaryTensor31 (p q e f : ℤ) (n m : ℕ)
    (x : Trunc P j M (p+1) m ⊗[k] ↥(piece k n e))
    (y : Trunc P j M (q+1) m ⊗[k] ↥(piece k n f)) :
    (strictNativeTrunc31 D₀ ((p+1)+(q+1)) m).rTensor (Forms k n)
      (HRForms.binary n q e f (Weight.χ k p • IntervalQuotient.b P j M (p+1) (q+1) m) x y) =
      HRForms.binary n q e f (Weight.χ k p • IntervalQuotient.b P l M (p+1) (q+1) m)
        ((strictNativeTrunc31 D₀ (p+1) m).rTensor (piece k n e) x)
        ((strictNativeTrunc31 D₀ (q+1) m).rTensor (piece k n f) y) := by
  refine originalBinaryTensorNatural31 n q e f
    (strictNativeTrunc31 D₀ (p+1) m) (strictNativeTrunc31 D₀ (q+1) m)
    (strictNativeTrunc31 D₀ ((p+1)+(q+1)) m)
    (Weight.χ k p • IntervalQuotient.b P j M (p+1) (q+1) m)
    (Weight.χ k p • IntervalQuotient.b P l M (p+1) (q+1) m) ?_ x y
  intro v w
  simp only [LinearMap.smul_apply,map_smul,strictNative_bracket31]

/-- The original same side R also commutes with every completed bracket,
with its shifted and homogeneous signs. -/
theorem actualSidePair_map31 (p q e f : ℤ) (n : ℕ)
    (x : (actualSideTower31 P j M (p+1)).Limit (piece k n e))
    (y : (actualSideTower31 P j M (q+1)).Limit (piece k n f)) :
    actualSideFormMap31 D₀ ((p+1)+(q+1)) (Forms k n)
      (((actualSideOps31 P j M).pair p q).value q e f x y) =
      ((actualSideOps31 P l M).pair p q).value q e f
        (actualSideFormMap31 D₀ (p+1) (piece k n e) x)
        (actualSideFormMap31 D₀ (q+1) (piece k n f) y) := by
  apply Subtype.ext
  funext m
  rw [actualSideFormMap_at31,Pair.value_at,Pair.value_at,actualSideFormMap_at31,actualSideFormMap_at31]
  exact actualSide_binaryTensor31 D₀ p q e f n m (x.val m) (y.val m)

#print axioms actualSideFormMap31
#print axioms actualSideFormMap_change31
#print axioms actualSide_dTensor31
#print axioms actualSide_binaryTensor31
#print axioms actualSidePair_map31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
