import HigherReconstruction.DiagonalBiactionCochain

/-! # Exact sign on the restriction of the absolute diagonal -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open DiagonalRight DiagonalTower DiagonalTensor DiagonalDGA DiagonalWeights
open FormalDiagonalHessian
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I] {p q n t : ℤ}
namespace Biaction
variable {A : DiagonalDGA.Algebra.{u,max u v} k} {D : Cochain.{u,max u v} k} (M : Biaction A D)

open DiagonalMixed DiagonalEnriched
variable {b : I → P k I} {F : P k I}
    (α : Morphism (RingHom.id k) A (ordinaryAlgebra b))
    (hi : ∀ n, Function.Injective (α.f.app n))

variable [CharZero k] (hb : Splits F b)
open DiagonalScalar DiagonalCurved CompletedDiagonalOperators

theorem diagonal_sign (x : (ordinaryK b).X n) (a : (ordinaryK b).X p)
    (c : (ordinaryK b).X q) :
    (diagonalModule hb).act (X := ()) (Y := ()) n (p+q) _ rfl
      (simple b ⟨p,q,rfl⟩ a c) x = twist (q*(n+p))
        (ordinaryMul b (show q+(n+p)=n+(p+q) by omega) c (ordinaryMul b rfl x a)) := by
  apply Subtype.ext
  rw [diagonal_action,sign_homogeneous (parity_twist (n+p) (x.val*a.val)
    (degree.mul x.property a.property))]
  unfold twist
  split
  · rfl
  · apply LinearMap.ext
    intro u
    exact map_neg c.val ((x.val*a.val) u)

theorem target_action (e : n+q=t) (i : Place q) (x : A.c.X i.p) (y : A.c.X i.q)
    (v : (ordinaryK b).X n) :
    ((envelopeInclusion α hi).res (diagonalModule hb)).act (X := ()) (Y := ()) n q t e
      (pure A.c A.c i x y) v =
        twist (i.q*(n+i.p))
          (ordinaryMul b (show i.q+(n+i.p)=t by have := i.sum;omega) (α.f.app i.q y)
            (ordinaryMul b rfl v (α.f.app i.p x))) := by
  change (diagonalModule hb).act (X := ()) (Y := ()) n q t e
    ((envelopeInclusion α hi).f.app q (pure A.c A.c i x y)) v = _
  rw [envelopeInclusion_pure]
  rcases i with ⟨p,r,eq⟩
  subst q t
  exact diagonal_sign hb v (α.f.app p x) (α.f.app r y)

#print axioms diagonal_sign
#print axioms target_action
end Biaction
end
end HigherReconstruction.DiagonalOrdinary
