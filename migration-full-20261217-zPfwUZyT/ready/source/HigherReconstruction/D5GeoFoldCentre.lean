import HigherReconstruction.D5GeoFoldMap
import HigherReconstruction.HHBlockField

/-!
Scalar centrality on the entire folded algebra follows from the two
crossed dual actions; it need not be separately supplied by geometry.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
open ResidueDual HHPrimitive
variable {K R W : Type u} [Field K] [Ring R] [Algebra K R] [Ring W] [Algebra K W]
  [Algebra (O K) R] {X : Fold K R W}

theorem Dual.centre (p : Dual X) (a : R) (comm : ∀ x, a*x=x*a) (v : W) :
    X.i a * v=v * X.i a := by
  obtain ⟨r,b,hb,rfl⟩ := X.split v
  have e : LinearMap.mulRight (O K) a=LinearMap.mulLeft (O K) a :=
    LinearMap.ext fun x => (comm x).symm
  have g : X.L a ⟨b,hb⟩=X.D a ⟨b,hb⟩ := by
    apply p.pair.injective
    apply LinearMap.ext
    intro z
    rw [p.left,p.right,e]
  rw [mul_add,add_mul,← map_mul,← map_mul,comm]
  exact congrArg (_ + ·) (congrArg Subtype.val g)

theorem Dual.scalar (p : Dual X) (a : O K) (v : W) :
    X.i (algebraMap (O K) R a)*v = v*X.i (algebraMap (O K) R a) :=
  p.centre _ (Algebra.commutes a) v

open Polynomial
theorem squares (root : Block.RootCondition K) (x : K) : ∃ y : K, y^2=x := by
  obtain ⟨y,hy⟩ := root (Polynomial.X^2-C x) (by rw [natDegree_X_pow_sub_C];decide)
  exact ⟨y,sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hy)⟩

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
