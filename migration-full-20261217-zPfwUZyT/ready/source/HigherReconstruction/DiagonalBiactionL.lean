import HigherReconstruction.DiagonalBiactionRaw
import HigherReconstruction.DiagonalOrdinarySides

/-!
# The two maps from B and Bᵒᵖ to L and their action on actual Y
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
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
open Side

abbrev Y := pair (embed_split hb)
abbrev Lc := hom (Y hb) (Y hb)

theorem mixed_D (f : End (Coeff k I) I) :
    (Y hb).D f = mixed (first.push k I (D b)) (second.push k I (D b)) f := by
  rw [first_D,second_D]
  rfl

def leftOp (p : ℤ) (a : (B b).X p) : (Lc hb).X p :=
  ⟨LinearMap.mulLeft (S k I) (first.push k I a.val),by
    intro n x hx
    rw [add_comm]
    exact degree.mul (first.push_wt a.property) hx⟩

def rightOp (q : ℤ) (c : (B b).X q) : (Lc hb).X q :=
  ⟨(LinearMap.mulRight (S k I) (second.push k I c.val)).comp (signOp q),by
    intro n x hx
    exact degree.mul (sign_wt q n hx) (second.push_wt c.property)⟩

def actPair (p q : ℤ) (a : (B b).X p) (c : (B b).X q) : (Lc hb).X (p+q) :=
  pull (Y hb) (Y hb) (Y hb) p q (p+q) rfl (rightOp hb q c) (leftOp hb p a)

theorem actPair_apply (p q : ℤ) (a : (B b).X p) (c : (B b).X q) (f : End (Coeff k I) I) :
    (actPair hb p q a c).val f = first.push k I a.val * (signOp q f * second.push k I c.val) := rfl

theorem push_delta (t : Side) (n : ℤ) (x : (B b).X n) :
    t.push k I (((B b).d n x).val) = delta (t.push k I (D b)) (t.push k I x.val) := by
  change changeRing I t.liftCoeffs (delta (D b) x.val) = _
  rw [delta_apply,(changeRing I t.liftCoeffs).map_sub,(changeRing I t.liftCoeffs).map_mul,
    (changeRing I t.liftCoeffs).map_mul,change_parity,delta_apply]

theorem leftOp_d (p : ℤ) (a : (B b).X p) :
    (Lc hb).d p (leftOp hb p a) = leftOp hb (p+1) ((B b).d p a) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  rw [hom_apply,mixed_D,mixed_D]
  change mixed _ _ (first.push k I a.val * f) - twist p (first.push k I a.val * _) =
    first.push k I (((B b).d p a).val) * f
  rw [push_delta]
  exact left_d _ _ _ _ p (parity_twist _ _ (first.push_wt a.property))

set_option maxHeartbeats 520000 in
theorem rightOp_d (q : ℤ) (c : (B b).X q) :
    (Lc hb).d q (rightOp hb q c) = rightOp hb (q+1) ((B b).d q c) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  rw [hom_apply,mixed_D,mixed_D]
  change mixed _ _ (signOp q f * second.push k I c.val) -
      twist q (signOp q _ * second.push k I c.val) =
    signOp (q+1) f * second.push k I (((B b).d q c).val)
  rw [push_delta]
  exact right_d _ _ _ _ q (parity_twist _ _ (first.push_wt (D_degree b)))
    (parity_twist _ _ (second.push_wt (D_degree b)))
    (parity_twist _ _ (second.push_wt c.property))

#print axioms actPair
#print axioms leftOp_d
#print axioms rightOp_d
end
end HigherReconstruction.DiagonalOrdinary
