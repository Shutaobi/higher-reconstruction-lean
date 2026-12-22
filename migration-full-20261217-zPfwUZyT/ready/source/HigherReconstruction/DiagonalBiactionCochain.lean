import HigherReconstruction.DiagonalBiactionModule

/-! # Concrete graded bimodule cochains with values in the actual endomorphism algebra -/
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

structure Coeval (M : Biaction A D) (α : Morphism (RingHom.id k) A (ordinaryAlgebra b))
    (n : ℤ) where
  app : ∀ {q t : ℤ}, n+q=t → D.X q →ₗ[k] (ordinaryK b).X t
  left : ∀ {p q s t l : ℤ} (e : p+q=s) (d : n+q=t) (g : n+s=l)
    (x : A.c.X p) (v : D.X q),
    app g (M.left e x v) = twist (n*p) (ordinaryMul b (show p+t=l by omega) (α.f.app p x) (app d v))
  right : ∀ {p q s t l : ℤ} (e : p+q=s) (d : n+p=t) (g : n+s=l)
    (v : D.X p) (x : A.c.X q),
    app g (M.right e v x) = ordinaryMul b (show t+q=l by omega) (app d v) (α.f.app q x)
  closed : ∀ {p q : ℤ} (e : n+p=q) (v : D.X p),
    (ordinaryK b).d q (app e v) =
      twist n (app (show n+(p+1)=q+1 by omega) (D.d p v))

#print axioms Coeval
end Biaction
end
end HigherReconstruction.DiagonalOrdinary
