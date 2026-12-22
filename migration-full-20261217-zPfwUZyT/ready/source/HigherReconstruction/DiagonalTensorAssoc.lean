import HigherReconstruction.DiagonalTensorProduct

/-!
# Unit and associativity of the absolute tensor multiplication

All identities hold as actual elements of the algebraic tensor; no
injectivity assumption on α is used.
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
open DiagonalTensor
variable (b : I → P k I) {p q n : ℤ}

theorem simple_congr {i j : Place n}
    {x : (ordinaryK b).X i.p} {y : (ordinaryK b).X i.q}
    {z : (ordinaryK b).X j.p} {w : (ordinaryK b).X j.q}
    (hp : i.p = j.p) (hx : x.val = z.val) (hy : y.val = w.val) :
    simple b i x y = simple b j z w := by
  obtain rfl : i = j := by
    rcases i with ⟨p,q,e⟩
    rcases j with ⟨r,s,d⟩
    change p=r at hp
    obtain rfl : q=s := by omega
    subst r
    rfl
  rw [show x=z from Subtype.ext hx,show y=w from Subtype.ext hy]

theorem absolute_unit (x : (absolute b).X p) :
    absoluteMul b (zero_add p) (absoluteUnit b) x = x ∧
    absoluteMul b (add_zero p) x (absoluteUnit b) = x := by
  induction x using induction_space (ordinaryK b) (ordinaryK b) with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,LinearMap.add_apply,hx.1,hy.1,hx.2,hy.2]; exact ⟨rfl,rfl⟩
  | basic i x y =>
    rw [absoluteUnit,absoluteMul_simple,absoluteMul_simple,show base.q*p=0 from zero_mul p,mul_zero,show ∀ z : (absolute b).X p, twist 0 z = z from fun _ => if_pos rfl,
      show ∀ z : (absolute b).X p, twist 0 z = z from fun _ => if_pos rfl]
    constructor
    · exact simple_congr b (zero_add i.p) (one_mul x.val) (mul_one y.val)
    · exact simple_congr b (add_zero i.p) (mul_one x.val) (one_mul y.val)

theorem absolute_d_unit : (absolute b).d 0 (absoluteUnit b) = 0 := by
  change diff (ordinaryK b) (ordinaryK b) 0 (pure _ _ base (unitB b) (unitB b)) = 0
  rw [diff_pure]
  dsimp only [base]
  rw [ordinary_d_unit,map_zero,LinearMap.zero_apply,map_zero]
  simp [twist]

theorem twist_outer {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module k A] [Module k B] [Module k C] (f : A →ₗ[k] B →ₗ[k] C)
    (m : ℤ) (x : A) (y : B) : f (twist m x) y = twist m (f x y) :=
  twist_map (f.flip y) m x

set_option maxHeartbeats 720000 in
theorem absolute_assoc_cell {r t : ℤ} (e : p+q=n) (d : n+r=t)
    (i : Place p) (j : Place q) (l : Place r)
    (x : (ordinaryK b).X i.p) (y : (ordinaryK b).X i.q)
    (z : (ordinaryK b).X j.p) (w : (ordinaryK b).X j.q)
    (u : (ordinaryK b).X l.p) (v : (ordinaryK b).X l.q) :
    absoluteMul b d (absoluteMul b e (simple b i x y) (simple b j z w)) (simple b l u v) =
    absoluteMul b (show p+(q+r)=t by omega) (simple b i x y)
      (absoluteMul b rfl (simple b j z w) (simple b l u v)) := by
  rw [absoluteMul_simple,twist_outer,absoluteMul_simple,absoluteMul_simple,twist_map,
    absoluteMul_simple,← twist_sum,← twist_sum]
  have ht : i.q*q+(placeProd e i j).q*r=j.q*r+i.q*(q+r) := by
    change i.q*q + (j.q+i.q)*r = _
    ring
  rw [ht]
  exact congrArg _ (simple_congr b (add_assoc i.p j.p l.p) (mul_assoc x.val z.val u.val)
    (mul_assoc v.val w.val y.val).symm)

set_option maxHeartbeats 640000 in
theorem absolute_assoc {r t : ℤ} (e : p+q=n) (d : n+r=t)
    (x : (absolute b).X p) (y : (absolute b).X q) (z : (absolute b).X r) :
    absoluteMul b d (absoluteMul b e x y) z =
    absoluteMul b (show p+(q+r)=t by omega) x (absoluteMul b rfl y z) := by
  induction x using induction_space (ordinaryK b) (ordinaryK b) with
  | zero => simp
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | basic i x₁ y₁ =>
    induction y using induction_space (ordinaryK b) (ordinaryK b) with
    | zero => simp
    | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
    | basic j u v =>
      induction z using induction_space (ordinaryK b) (ordinaryK b) with
      | zero => simp
      | add x y hx hy => simp only [map_add,hx,hy]
      | basic l a c => exact absolute_assoc_cell b e d i j l x₁ y₁ u v a c

#print axioms absolute_unit
#print axioms absolute_d_unit
#print axioms absolute_assoc
end
end HigherReconstruction.DiagonalOrdinary
