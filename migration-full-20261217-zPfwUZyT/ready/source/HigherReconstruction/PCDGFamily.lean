import HigherReconstruction.PCOrdinaryLaws
import Mathlib.Algebra.DirectSum.Algebra

/-!
# Realization of homogeneous word data as an actual direct sum algebra

Unlike the product of test spaces used for the vacuum, this is a
direct sum over word weights. Each summand may be complete separately.
-/
noncomputable section
namespace HigherReconstruction.PCTensor
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.PCTensor.Words
open scoped DirectSum
universe u

structure Family (k : Type u) [Field k] where
  A : ℕ → Type u
  [add : ∀ n, AddCommGroup (A n)]
  [mod : ∀ n, Module k (A n)]
  unit : A 0
  op : ∀ n m, A n →ₗ[k] A m →ₗ[k] A (n+m)
  left : ∀ n x, reindex A (Nat.zero_add n) (op 0 n unit x) = x
  right : ∀ n x, op n 0 x unit = x
  assoc : ∀ n m p x y z, op (n+m) p (op n m x y) z =
    reindex A (Nat.add_assoc n m p).symm (op n (m+p) x (op m p y z))
  d : ∀ n, A (n+1) →ₗ[k] A n
  square : ∀ n x, d n (d (n+1) x) = 0
  dRight : ∀ n x a, d n (op (n+1) 0 x a) = op n 0 (d n x) a
  dLeft : ∀ m a y, d m (reindex A (Nat.zero_add (m+1)) (op 0 (m+1) a y)) =
    reindex A (Nat.zero_add m) (op 0 m a (d m y))
  dBoth : ∀ n m x y,
    d (n+(m+1)) (reindex A (product_index n m) (op (n+1) (m+1) x y)) =
    op n (m+1) (d n x) y + sign k (n+1) • reindex A (succ_index n m) (op (n+1) m x (d m y))

attribute [instance] Family.add Family.mod

namespace Family
variable {k : Type u} [Field k] (S : Family k)

theorem same {n m : ℕ} (e : n = m) {x : S.A n} {y : S.A m}
    (h : reindex S.A e x = y) :
    GradedMonoid.mk (A:=S.A) n x = GradedMonoid.mk (A:=S.A) m y := by
  cases e
  exact congrArg (GradedMonoid.mk (A:=S.A) _) h

local instance baseOne : GradedMonoid.GOne S.A := ⟨S.unit⟩
local instance baseMul : GradedMonoid.GMul S.A := ⟨fun {i j} x y => S.op i j x y⟩

instance ring : DirectSum.GRing S.A where
  one := S.unit
  mul {i j} x y := S.op i j x y
  mul_zero x := map_zero _
  zero_mul {i j} x := by
    change S.op i j 0 x = 0
    rw [map_zero,LinearMap.zero_apply]
  mul_add x y z := map_add _ _ _
  add_mul {i j} x y z := by
    change S.op i j (x+y) z = S.op i j x z + S.op i j y z
    rw [map_add,LinearMap.add_apply]
  one_mul x := S.same (Nat.zero_add _) (S.left x.1 x.2)
  mul_one x := S.same (Nat.add_zero _) (S.right x.1 x.2)
  mul_assoc x y z := (S.same (Nat.add_assoc _ _ _).symm
    (S.assoc x.1 y.1 z.1 x.2 y.2 z.2).symm).symm
  natCast n := n • S.unit
  natCast_zero := zero_smul ℕ _
  natCast_succ n := succ_nsmul _ _
  intCast i := i • S.unit
  intCast_ofNat n := natCast_zsmul _ _
  intCast_negSucc_ofNat n := negSucc_zsmul _ _

theorem scalar_left (r : k) (x : GradedMonoid S.A) :
    GradedMonoid.mk (A:=S.A) 0 (r • S.unit) * x = r • x := by
  have he : GradedMonoid.mk (A:=S.A) 0 (r • S.unit) * x = r • ((1 : GradedMonoid S.A) * x) := by
    change GradedMonoid.mk (A:=S.A) _ (S.op 0 x.1 (r • S.unit) x.2) =
      GradedMonoid.mk (A:=S.A) _ (r • S.op 0 x.1 S.unit x.2)
    rw [map_smul,LinearMap.smul_apply]
  rw [he,one_mul]

theorem scalar_right (r : k) (x : GradedMonoid S.A) :
    x * GradedMonoid.mk (A:=S.A) 0 (r • S.unit) = r • x := by
  have he : x * GradedMonoid.mk (A:=S.A) 0 (r • S.unit) = r • (x * (1 : GradedMonoid S.A)) := by
    change GradedMonoid.mk (A:=S.A) _ (S.op x.1 0 x.2 (r • S.unit)) =
      GradedMonoid.mk (A:=S.A) _ (r • S.op x.1 0 x.2 S.unit)
    rw [map_smul]
  rw [he,mul_one]

instance algebra : DirectSum.GAlgebra k S.A where
  toFun := (LinearMap.toSpanSingleton k _ S.unit).toAddMonoidHom
  map_one := one_smul k S.unit
  map_mul r s := by
    change GradedMonoid.mk (A:=S.A) 0 ((r*s) • S.unit) =
      GradedMonoid.mk (A:=S.A) 0 (S.op 0 0 (r • S.unit) (s • S.unit))
    rw [map_smul,S.right,mul_smul,smul_comm r s]
  commutes r x := (S.scalar_left r x).trans (S.scalar_right r x).symm
  smul_def r x := (S.scalar_left r x).symm

abbrev Total := ⨁ i, S.A i
abbrev inc (n : ℕ) := DirectSum.lof k ℕ S.A n

theorem inc_unit : S.inc 0 S.unit = (1 : S.Total) := rfl

theorem inc_mul (n m : ℕ) (x : S.A n) (y : S.A m) :
    S.inc n x * S.inc m y = S.inc (n+m) (S.op n m x y) :=
  DirectSum.of_mul_of x y

theorem inc_move {n m : ℕ} (e : n=m) (x : S.A n) :
    S.inc m (reindex S.A e x) = S.inc n x := by
  cases e
  rfl

#print axioms ring
#print axioms algebra
#print axioms inc_unit
#print axioms inc_mul
end Family
end HigherReconstruction.PCTensor
