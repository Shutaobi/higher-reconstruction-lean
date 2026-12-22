import HigherReconstruction.DiagonalBiactionDiagonal
import HigherReconstruction.DiagonalActionScalars

/-! # The left Koszul sign cancels exactly the right-module interchange sign -/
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

namespace Coeval
variable {M : Biaction A D} {α : Morphism (RingHom.id k) A (ordinaryAlgebra b)}
  [CharZero k] (z : Coeval M α n) (hb : Splits F b)
  (hi : ∀ n, Function.Injective (α.f.app n))

set_option maxHeartbeats 600000 in
theorem respects_pure {r s l : ℤ} (a : q+r=s) (d : n+q=t) (c : n+s=l) (e : t+r=l)
    (i : Place r) (x : A.c.X i.p) (y : A.c.X i.q) (v : D.X q) :
    z.app c (M.operation a (pure A.c A.c i x y) v) =
      ((envelopeInclusion α hi).res (diagonalModule hb)).act (X := ()) (Y := ()) t r l e
        (pure A.c A.c i x y) (z.app d v) := by
  rw [operation_pure,target_action,twist_map,
    z.left _ (show n+(q+i.p)=t+i.p by omega) _,z.right _ d _,← twist_sum]
  rw [show i.q*(q+i.p)+n*i.q=i.q*(t+i.p) by rw [← d];ring]

def asFamily : Family (M.asModule α hi)
    ((envelopeInclusion α hi).res (diagonalModule hb)) n :=
  fun _ q t e => {
    toFun := z.app e.down
    map_add' x y := map_add (z.app e.down) x y
    map_smul' c x := by
      change z.app e.down (c • (show D.X q from x)) =
        CompletedDiagonalSpecialization.baseSpec (constantMap k I c) • (show rows k I t from z.app e.down x)
      rw [baseSpec_k,map_smul]
      rfl }

theorem respects : Respects (z.asFamily hb hi) := by
  intro X Y q r s t l a d c e g v
  change z.app c (M.operation a g v) =
    ((envelopeInclusion α hi).res (diagonalModule hb)).act (X := ()) (Y := ()) t r l e g (z.app d v)
  induction g using induction_space A.c A.c with
  | zero => simp
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | basic i x y => exact z.respects_pure hb hi a d c e i x y v

#print axioms respects_pure
#print axioms respects
end Coeval
end Biaction
end
end HigherReconstruction.DiagonalOrdinary
