import HigherReconstruction.DiagonalActionsLinear

/-!
# The actual absolute algebraic tensor map into L

The algebraic tensor over k used here is an unbounded direct sum.
The dg sign on each generator follows from composition on Y and the
two checked maps B,Bᵒᵖ → L.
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
open DiagonalTensor Side
abbrev absolute (b : I → P k I) := total (ordinaryK b) (ordinaryK b)

def tensorMap (n : ℤ) : (absolute b).X n →ₗ[k] (Lk hb).X n :=
  DiagonalTensor.lift (ordinaryK b) (ordinaryK b) (cell hb)

theorem tensorMap_pure {n : ℤ} (i : Place n) (x : (ordinaryK b).X i.p)
    (y : (ordinaryK b).X i.q) :
    tensorMap hb n (pure (ordinaryK b) (ordinaryK b) i x y) = cell hb i x y :=
  lift_pure (ordinaryK b) (ordinaryK b) (cell hb) i x y

theorem cell_pull {n : ℤ} (i : Place n) (x : (ordinaryK b).X i.p) (y : (ordinaryK b).X i.q) :
    cell hb i x y = pull (Y hb) (Y hb) (Y hb) i.p i.q n i.sum
      (rightOp hb _ y) (leftOp hb _ x) := rfl

theorem compose_d {n : ℤ} (i : Place n) (x : (Lk hb).X i.p) (y : (Lk hb).X i.q) :
    (Lk hb).d n (compose hb i.p i.q n i.sum x y) =
      compose hb i.l.p i.l.q _ i.l.sum ((Lk hb).d i.p x) y +
      twist i.p (compose hb i.r.p i.r.q _ i.r.sum x ((Lk hb).d i.q y)) := by
  rcases i with ⟨p,q,rfl⟩
  exact pull_d (Y hb) (Y hb) (Y hb) p q x y

theorem leftLinear_d (p : ℤ) (x : (ordinaryK b).X p) :
    (Lk hb).d p (leftLinear hb p x) = leftLinear hb (p+1) ((ordinaryK b).d p x) :=
  leftOp_d hb p x

theorem rightLinear_d (q : ℤ) (x : (ordinaryK b).X q) :
    (Lk hb).d q (rightLinear hb q x) = rightLinear hb (q+1) ((ordinaryK b).d q x) :=
  rightOp_d hb q x

theorem cell_d {n : ℤ} (i : Place n) (x : (ordinaryK b).X i.p) (y : (ordinaryK b).X i.q) :
    (Lk hb).d n (cell hb i x y) = cell hb i.l ((ordinaryK b).d i.p x) y +
      twist i.p (cell hb i.r x ((ordinaryK b).d i.q y)) := by
  have he := compose_d hb i (leftLinear hb i.p x) (rightLinear hb i.q y)
  rw [leftLinear_d,rightLinear_d] at he
  exact he

set_option maxHeartbeats 600000 in
theorem tensorMap_d (n : ℤ) (x : (absolute b).X n) :
    (Lk hb).d n (tensorMap hb n x) = tensorMap hb (n+1) ((absolute b).d n x) := by
  induction x using induction_space (ordinaryK b) (ordinaryK b) with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | basic i x y =>
    change _ = tensorMap hb (n+1) (diff (ordinaryK b) (ordinaryK b) n _)
    rw [diff_pure,tensorMap_pure,map_add,twist_map,tensorMap_pure,tensorMap_pure]
    exact cell_d hb i x y

def alpha : Chain (absolute b) (Lk hb) where
  app := tensorMap hb
  comm := tensorMap_d hb

theorem alpha_pure {n : ℤ} (i : Place n) (x : (ordinaryK b).X i.p)
    (y : (ordinaryK b).X i.q) :
    (alpha hb).app n (pure (ordinaryK b) (ordinaryK b) i x y) = cell hb i x y :=
  tensorMap_pure hb i x y

#print axioms cell_d
#print axioms alpha
#print axioms alpha_pure
end
end HigherReconstruction.DiagonalOrdinary
