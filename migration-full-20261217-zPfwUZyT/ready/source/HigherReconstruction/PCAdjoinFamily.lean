import HigherReconstruction.PCDGDifferential

/-!
# Passing from compatible maps on all the homogeneous pieces to a dg map

The source is the actual unital h-adjoined quotient, not a second
abstract direct sum. Its established internal direct-sum theorem grants
the unique finite decomposition into h-weights.
-/
noncomputable section
namespace HigherReconstruction.PCTensor
open HigherReconstruction.HAdjoin
open HigherReconstruction.CompletedBarUnitInsertion
open scoped DirectSum
universe u

structure FromAdjoin {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (X : Data k Λ) (S : Family k) where
  f : ∀ n, X.piece n →ₗ[k] S.A n
  unit : f 0 ⟨1,by simpa only [map_one] using X.i_mem 1⟩ = S.unit
  mult : ∀ n m (x : X.piece n) (y : X.piece m) (z : X.piece (n+m)),
    z.val = x.val * y.val → f (n+m) z = S.op n m (f n x) (f m y)
  chain : ∀ n x, f n (X.down n x) = S.d n (f (n+1) x)

namespace FromAdjoin
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  {X : Data k Λ} {S : Family k} (F : FromAdjoin X S)

def split (X : Data k Λ) : X.Q ≃ₗ[k] ⨁ n, ↥(X.piece n) :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap X.piece) X.internal).symm

theorem split_piece (X : Data k Λ) (n : ℕ) (x : X.piece n) :
    split X x.val = DirectSum.lof k ℕ (fun j => ↥(X.piece j)) n x := by
  apply (split X).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (DirectSum.coeLinearMap_of X.piece n x).symm

theorem weights (P : X.Q → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hi : ∀ n (x : X.piece n), P x.val) (z : X.Q) :
    P z := by
  obtain ⟨u,rfl⟩ := (split X).symm.surjective z
  induction u using DirectSum.induction_on with
  | zero => rw [map_zero]; exact hz
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | of n x =>
    change P (DirectSum.coeLinearMap X.piece (DirectSum.of _ n x))
    rw [DirectSum.coeLinearMap_of]
    exact hi n x

def parts (n : ℕ) := (S.inc n).comp (F.f n)

def linear : X.Q →ₗ[k] S.Total :=
  (DirectSum.toModule k ℕ S.Total F.parts).comp (split X).toLinearMap

theorem part (n : ℕ) (x : X.piece n) : F.linear x.val = S.inc n (F.f n x) := by
  change DirectSum.toModule k ℕ S.Total F.parts (split X x.val) = _
  rw [split_piece,DirectSum.toModule_lof]
  rfl

theorem unit_eq : F.linear 1 = 1 := by
  let x : X.piece 0 := ⟨1,by simpa only [map_one] using X.i_mem 1⟩
  exact (F.part 0 x).trans ((congrArg (S.inc 0) F.unit).trans S.inc_unit)

theorem product_eq (a b : X.Q) : F.linear (a*b) = F.linear a * F.linear b := by
  refine weights (X:=X) (fun v => F.linear (v*b) = F.linear v * F.linear b)
    (by simp only [zero_mul,map_zero]) ?_ ?_ a
  · intro x y hx hy
    rw [add_mul,map_add,map_add,add_mul,hx,hy]
  intro n x
  refine weights (X:=X) (fun v => F.linear (x.val*v) = F.linear x.val * F.linear v)
    (by simp only [mul_zero,map_zero]) ?_ ?_ b
  · intro u v hu hv
    rw [mul_add,map_add,map_add,mul_add,hu,hv]
  intro m y
  let z : X.piece (n+m) := ⟨x.val * y.val,by rw [Nat.add_comm]; exact X.piece_mul x.property y.property⟩
  exact (F.part (n+m) z).trans ((congrArg (S.inc (n+m)) (F.mult n m x y z rfl)).trans
    ((S.inc_mul n m _ _).symm.trans (congrArg₂ (· * ·) (F.part n x).symm (F.part m y).symm)))

def hom : X.Q →ₐ[k] S.Total := AlgHom.ofLinearMap F.linear F.unit_eq F.product_eq

theorem hom_piece (n : ℕ) (x : X.piece n) : F.hom x.val = S.inc n (F.f n x) := F.part n x

theorem delta (a : X.Q) : S.delta (F.hom a) = F.hom (X.d a) := by
  refine weights (X:=X) (fun v => S.delta (F.hom v) = F.hom (X.d v))
    (by simp only [map_zero]) ?_ ?_ a
  · intro x y hx hy
    simp only [map_add,hx,hy]
  intro n x
  rw [F.hom_piece]
  cases n with
  | zero => rw [S.delta_zero,X.d_piece0 x.val x.property,map_zero]
  | succ n =>
    rw [S.delta_succ,← F.chain]
    exact (F.hom_piece n (X.down n x)).symm

theorem parity (a : X.Q) : S.parity (F.hom a) = F.hom (X.sign a) := by
  refine weights (X:=X) (fun v => S.parity (F.hom v) = F.hom (X.sign v))
    (by simp only [map_zero]) ?_ ?_ a
  · intro x y hx hy
    simp only [map_add,hx,hy]
  intro n x
  rw [X.sign_piece x.val x.property,map_smul,F.hom_piece,S.parity_inc]
  rfl

#print axioms split_piece
#print axioms product_eq
#print axioms hom_piece
#print axioms delta
#print axioms parity
end FromAdjoin
end HigherReconstruction.PCTensor
