import HigherReconstruction.DiagonalAlgebraicTensor
import HigherReconstruction.DiagonalCoordinateFrame

/-!
# The field Künneth input and comparison on a tensor basis

Only the spanning assertion of field Künneth is needed, for ordinary
direct-sum totalization. Independence follows separately by the actual
target coefficient tests. No completion is involved in this statement.
-/
namespace HigherReconstruction.DiagonalTensor
noncomputable section
open DiagonalTower DiagonalWeights
open scoped TensorProduct Classical
universe u v
variable {k : Type u} [Field k] {C D : Cochain.{u,v} k}
variable {J K : ℤ → Type}

structure Pair (J K : ℤ → Type) (n : ℤ) where
  atPos : Place n
  a : J atPos.p
  c : K atPos.q

def product (x : ListOf C J) (y : ListOf D K) : ListOf (total C D) (Pair J K) where
  term _ j := pure C D j.atPos (x.term _ j.a) (y.term _ j.c)
  closed n j := by
    change diff C D n (pure C D j.atPos _ _) = 0
    rw [diff_pure,x.closed,y.closed,map_zero,LinearMap.zero_apply,map_zero]
    simp [twist]

def FieldKunneth (k : Type u) [Field k] : Prop :=
  ∀ {C D : Cochain.{u,v} k} {J K : ℤ → Type} (x : ListOf C J) (y : ListOf D K),
    x.Spans → y.Spans → (product x y).Spans

theorem compare {E : Cochain.{u,v} k} (κ : FieldKunneth.{u,v} k)
    (x : ListOf C J) (y : ListOf D K) (hx : x.Spans) (hy : y.Spans)
    (A : Data E (Pair J K)) (f : Chain (total C D) E) (hf : Matches A (product x y) f) :
    Quasi f :=
  matches_quasi _ _ _ hf (κ x y hx hy)

#print axioms product
#print axioms compare
end
end HigherReconstruction.DiagonalTensor
