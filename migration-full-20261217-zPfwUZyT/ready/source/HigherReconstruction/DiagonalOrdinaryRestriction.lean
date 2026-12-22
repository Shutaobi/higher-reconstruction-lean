import HigherReconstruction.DiagonalTraceModule
import HigherReconstruction.DiagonalBiactionL

/-!
# Restriction of the augmentation to the ordinary diagonal bimodule

For a right module over B⊗Bᵒᵖ the action is x·(a⊗cᵒᵖ) =
c σ^q(xa) where q=|c|, i.e. the sign is (−1)^{q(|x|+|a|)}.
We prove that the transported action has exactly this formula.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)
open Side DiagonalComparison

omit [CharZero k] in
theorem red_sign (q : ℤ) (f : End (Coeff k I) I) :
    red k I (signOp q f) = signOp q (red k I f) := by
  rw [sign_apply,sign_apply]
  split
  · rfl
  · exact change_parity specialize f

omit [CharZero k] in
theorem pair_action (p q : ℤ) (a : (B b).X p) (c : (B b).X q)
    (x : ordinary k I) (f : End (Coeff k I) I) :
    pairing x ((actPair hb p q a c).val f) =
    pairing (c.val * signOp q (x*a.val)) f := by
  rw [pair_apply,actPair_apply,(red k I).map_mul,(red k I).map_mul,red_sign,red_push,red_push,
    ← mul_assoc x,trace_switch _ _ _ q (parity_twist q c.val c.property),pair_apply]

theorem action_formula (n p q : ℤ) (x : (B b).X n) (a : (B b).X p) (c : (B b).X q) :
    ((asL hb).act (X := ()) (Y := ()) n (p+q) _ rfl (actPair hb p q a c) x).val =
    c.val * signOp q (x.val*a.val) := by
  have h := (changeAction hb).act_eval (X := ()) (Y := ()) n (p+q) _ rfl
    (actPair hb p q a c) x
  have ht : pairing (((asL hb).act (X := ()) (Y := ()) n (p+q) _ rfl
      (actPair hb p q a c) x).val) = pairing (c.val * signOp q (x.val*a.val)) := by
    apply LinearMap.ext
    intro f
    exact (DFunLike.congr_fun (congrArg Subtype.val h) f).trans (pair_action hb p q a c x.val f)
  exact Function.LeftInverse.injective decode_pair ht

theorem augment_bimodule (n p q : ℤ) (x : (DiagonalPhi.phi (embed_split hb)).X n)
    (a : (B b).X p) (c : (B b).X q) :
    (((augment hb).atObj ()).app (n+(p+q))
      ((evaluated (embed_split hb)).act (X := ()) (Y := ()) n (p+q) _ rfl
        (actPair hb p q a c) x)).val =
      c.val * signOp q ((((augment hb).atObj ()).app n x).val * a.val) := by
  rw [(augment hb).natural,action_formula]

#print axioms pair_action
#print axioms action_formula
#print axioms augment_bimodule
end
end HigherReconstruction.DiagonalOrdinary
