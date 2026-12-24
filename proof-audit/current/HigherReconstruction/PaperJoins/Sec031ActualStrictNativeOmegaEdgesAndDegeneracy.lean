import HigherReconstruction.PaperJoins.Sec031ActualNativeStrictTruncatedFormsNaturality
import HigherReconstruction.PaperJoins.Sec031ActualNativeStrictGradedTensorKoszul

/-! The actual original strict arrow on completed polynomial-form one
simplices. The same quotient map sends both γ and ξ, preserves both
evaluations and the genuine finite quotient MC equations, and also commutes
with the constant pullback from the actual scalar vertex into any chosen
degree-zero form algebra. No component map or inverse is assumed. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.IntervalQuotient
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR
open scoped TensorProduct
open Finset
section GenericEquations
variable {k : Type} [Field k]
variable {U V W U' V' W' : Type} [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U'] [Module k U'] [AddCommGroup V'] [Module k V']
  [AddCommGroup W'] [Module k W']

private theorem nativePolyEvaluationMap31 (f : V →ₗ[k] V') (a : k)
    (z : V ⊗[k] Polynomial k) :
    CompletedInterval.ev a (f.rTensor (Polynomial k) z) = f (CompletedInterval.ev a z) := by
  induction z with
  | zero => simp
  | tmul v w => simp only [LinearMap.rTensor_tmul,CompletedInterval.ev_pure,map_smul]
  | add x y hx hy => simp only [map_add,hx,hy]

private theorem nativePolyDerivativeMap31 (f : V →ₗ[k] V')
    (z : V ⊗[k] Polynomial k) :
    Polynomial.derivative.lTensor V' (f.rTensor (Polynomial k) z) =
      f.rTensor (Polynomial k) (Polynomial.derivative.lTensor V z) := by
  induction z with
  | zero => simp
  | tmul v w => simp only [LinearMap.rTensor_tmul,LinearMap.lTensor_tmul]
  | add a b ha hb => simp only [map_add,ha,hb]

private theorem nativePolyLinearMap31 (f : V →ₗ[k] V') (g : W →ₗ[k] W')
    (d : V →ₗ[k] W) (d' : V' →ₗ[k] W') (h : ∀ x, g (d x) = d' (f x))
    (z : V ⊗[k] Polynomial k) :
    g.rTensor (Polynomial k) (d.rTensor (Polynomial k) z) =
      d'.rTensor (Polynomial k) (f.rTensor (Polynomial k) z) := by
  induction z with
  | zero => simp
  | tmul v w => simp only [LinearMap.rTensor_tmul,h]
  | add a b ha hb => simp only [map_add,ha,hb]

private theorem nativePolyBracketMap31
    (f : V →ₗ[k] V') (g : U →ₗ[k] U') (h : W →ₗ[k] W')
    (B : V →ₗ[k] U →ₗ[k] W) (B' : V' →ₗ[k] U' →ₗ[k] W')
    (e : ∀ x y, h (B x y) = B' (f x) (g y))
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k) :
    h.rTensor (Polynomial k) (CompletedInterval.bracket B x y) =
      CompletedInterval.bracket B' (f.rTensor (Polynomial k) x) (g.rTensor (Polynomial k) y) := by
  induction x with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul v p =>
    induction y with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul u q =>
      simp only [CompletedInterval.bracket_pure,LinearMap.rTensor_tmul,e]

/-- This works directly with the old actual tensor equations, avoiding
expanding the large normalized coefficient quotients via their rows. -/
private theorem nativePolyEquationsMap31
    (r₀ : U →ₗ[k] U') (r₁ : V →ₗ[k] V') (r₂ : W →ₗ[k] W')
    {d₀ : U →ₗ[k] V} {d₁ : V →ₗ[k] W}
    {b₁₀ : V →ₗ[k] U →ₗ[k] V} {b₁₁ : V →ₗ[k] V →ₗ[k] W}
    (d₀' : U' →ₗ[k] V') (d₁' : V' →ₗ[k] W')
    (b₁₀' : V' →ₗ[k] U' →ₗ[k] V') (b₁₁' : V' →ₗ[k] V' →ₗ[k] W')
    (hd₀ : ∀ x, r₁ (d₀ x) = d₀' (r₀ x))
    (hd₁ : ∀ x, r₂ (d₁ x) = d₁' (r₁ x))
    (hb₁₀ : ∀ x y, r₁ (b₁₀ x y) = b₁₀' (r₁ x) (r₀ y))
    (hb₁₁ : ∀ x y, r₂ (b₁₁ x y) = b₁₁' (r₁ x) (r₁ y))
    {u v : V} {x : V ⊗[k] Polynomial k} {y : U ⊗[k] Polynomial k}
    (hx : CompletedInterval.Equations d₀ d₁ b₁₀ b₁₁ u v x y) :
    CompletedInterval.Equations d₀' d₁' b₁₀' b₁₁' (r₁ u) (r₁ v)
      (r₁.rTensor (Polynomial k) x) (r₀.rTensor (Polynomial k) y) := by
  constructor
  · rw [nativePolyEvaluationMap31,hx.start]
  · rw [nativePolyEvaluationMap31,hx.finish]
  · have h := congrArg (r₂.rTensor (Polynomial k)) hx.curvature
    simpa only [map_add,map_smul,map_zero,nativePolyLinearMap31 r₁ r₂ d₁ d₁' hd₁,
      nativePolyBracketMap31 r₁ r₁ r₂ b₁₁ b₁₁' hb₁₁] using h
  · have h := congrArg (r₁.rTensor (Polynomial k)) hx.evolution
    rw [nativePolyDerivativeMap31]
    simpa only [map_add,nativePolyLinearMap31 r₀ r₁ d₀ d₀' hd₀,
      nativePolyBracketMap31 r₁ r₀ r₁ b₁₀ b₁₀' hb₁₀] using h
end GenericEquations

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {j l : Side} {M : ℤ} {R : Module.End k (Arrays P)}
variable (D₀ : DRData P j l M R)

theorem strictNative_eval31 (p : ℤ) (m : ℕ) (a : k)
    (x : Trunc P j M p m ⊗[k] Polynomial k) :
    CompletedInterval.ev a ((strictNativeTrunc31 D₀ p m).rTensor (Polynomial k) x) =
      strictNativeTrunc31 D₀ p m (CompletedInterval.ev a x) := by
  induction x with
  | zero => simp
  | tmul v w => simp only [LinearMap.rTensor_tmul,CompletedInterval.ev_pure,map_smul]
  | add x y hx hy => simp only [map_add,hx,hy]

/-- Actual constant polynomial forms, also for Ω⁰(Δ^q) of any dimension
q, use the scalar unit of that very algebra; this is not a new choice of
vertex nor a degree-blind map on differential forms. -/
theorem strictNative_constantSimplex31 {A : Type} [CommRing A] [Algebra k A]
    (x : Pos P j M 1) (m : ℕ) :
    (strictNativeTrunc31 D₀ 1 m).rTensor A
      ((Algebra.linearMap k A).lTensor (Trunc P j M 1 m)
        ((Hochschild.chart P j M x).val m)) =
      (Algebra.linearMap k A).lTensor (Trunc P l M 1 m)
        ((Hochschild.chart P l M (strictNativePos31 D₀ 1 x)).val m) := by
  rw [← strictNative_forms_natural31 D₀ 1 m (Algebra.linearMap k A),
    strictNative_zeroSimplex_tensor31]

theorem strictNative_initial31 (u : Vert P j M) :
    strictNativePos31 D₀ 1 (Hochschild.initial u) =
      Hochschild.initial (straight D₀ u) := by
  apply Subtype.ext
  rfl

/-- Completed tensor coordinates, with the original compatible down maps.
Nothing is interchanged between tensor products and inverse limits. -/
def strictNativeCompletedPoly31 (p : ℤ)
    (x : Hochschild.chain P j M p) : Hochschild.chain P l M p :=
  ⟨fun m => (strictNativeTrunc31 D₀ p m).rTensor (Polynomial k) (x.val m),
    strictNative_forms_compatible31 D₀ p x.val x.property⟩

theorem strictNativeCompletedPoly_at31 (p : ℤ)
    (x : Hochschild.chain P j M p) (m : ℕ) :
    (strictNativeCompletedPoly31 D₀ p x).val m =
      (strictNativeTrunc31 D₀ p m).rTensor (Polynomial k) (x.val m) := rfl

theorem strictNative_actual_row31 (p q : ℤ) (m n : ℕ)
    (x : Trunc P j M p m ⊗[k] Polynomial k)
    (y : Trunc P j M q m ⊗[k] Polynomial k) :
    strictNativeTrunc31 D₀ (p+q) m
      (row (CompletedInterval.expand k _ x) (CompletedInterval.expand k _ y) n) =
        row (CompletedInterval.expand k _
          ((strictNativeTrunc31 D₀ p m).rTensor (Polynomial k) x))
          (CompletedInterval.expand k _
            ((strictNativeTrunc31 D₀ q m).rTensor (Polynomial k) y)) n := by
  simp only [row,map_sum,strictNative_bracket31,strictNative_oneSimplex_coeff31]

set_option maxHeartbeats 900000 in
theorem strictNative_level31 (u v : Vert P j M) (m : ℕ)
    (x : Trunc P j M 1 m ⊗[k] Polynomial k)
    (y : Trunc P j M 0 m ⊗[k] Polynomial k)
    (h : Hochschild.level u v m x y) :
    Hochschild.level (straight D₀ u) (straight D₀ v) m
      ((strictNativeTrunc31 D₀ 1 m).rTensor (Polynomial k) x)
      ((strictNativeTrunc31 D₀ 0 m).rTensor (Polynomial k) y) := by
  unfold Hochschild.level at h ⊢
  have e := nativePolyEquationsMap31
    (strictNativeTrunc31 D₀ 0 m) (strictNativeTrunc31 D₀ 1 m) (strictNativeTrunc31 D₀ 2 m)
    (d P l M 0 m) (d P l M 1 m) (b P l M 1 0 m) (b P l M 1 1 m)
    (fun z => strictNative_d31 D₀ 0 m z) (fun z => strictNative_d31 D₀ 1 m z)
    (fun z w => strictNative_bracket31 D₀ 1 0 m z w)
    (fun z w => strictNative_bracket31 D₀ 1 1 m z w) h
  simpa only [strictNative_cut31,strictNative_initial31] using e

/-- This does not choose any new polynomial edge: the two completed tensors
are the actual images of the same two source tensors. -/
def strictNativeOmegaArrow31 (u v : Vert P j M)
    (z : Hochschild.Omega u v) : Hochschild.Omega (straight D₀ u) (straight D₀ v) :=
  ⟨⟨strictNativeCompletedPoly31 D₀ 1 z.val.1,strictNativeCompletedPoly31 D₀ 0 z.val.2⟩,
    fun m => strictNative_level31 D₀ u v m (z.val.1.val m) (z.val.2.val m) (z.property m)⟩

def strictNativeForward31 : Sketch.Covers (X:=arrays P j M) (Y:=arrays P l M) (straight D₀) :=
  fun u v z => Hochschild.identify (straight D₀ u) (straight D₀ v)
    (strictNativeOmegaArrow31 D₀ u v ((Hochschild.identify u v).symm z))

#print axioms strictNative_eval31
#print axioms strictNative_constantSimplex31
#print axioms strictNativeCompletedPoly31
#print axioms strictNative_level31
#print axioms strictNativeOmegaArrow31
#print axioms strictNativeForward31
end HigherReconstruction.OddRoof.Taylor.Prism.IntervalQuotient
end
