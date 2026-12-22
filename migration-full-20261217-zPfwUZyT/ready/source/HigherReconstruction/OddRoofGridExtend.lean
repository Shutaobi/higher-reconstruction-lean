import HigherReconstruction.OddRoofGridGuard
/-! Actual extension: the value at each normalized word is a finite
sum. The tail condition follows word by word, without identifying
an algebraic tensor product with a completed one. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}


variable {R : Table P} (hW : 1 < W)

def extend (hW : 1 < W) (R : Table P) (u : Word k I) : Arrays P :=
  fun w => eval hW (cutoff I W (out u) w.length) R u w

omit [Fintype I] [DecidableEq I] in
theorem replace (u v : Word k I) (p : ℤ) (x y : LP k I) :
    out (u++(p,x)::v) = out (u++(p,y)::v) := by simp [out,shift]

theorem extend_add (R : Table P) (u v : Word k I) (p : ℤ) (x y : LP k I) :
    extend hW R (u++(p,x+y)::v) =
      extend hW R (u++(p,x)::v) + extend hW R (u++(p,y)::v) := by
  funext w
  rw [Pi.add_apply,extend,extend,extend,replace u v p (x+y) x,replace u v p y x,
    eval_add,Pi.add_apply]

theorem extend_scale (R : Table P) (u v : Word k I) (p : ℤ) (c : k) (x : LP k I) :
    extend hW R (u++(p,c • x)::v) = c • extend hW R (u++(p,x)::v) := by
  funext w
  rw [Pi.smul_apply,extend,extend,replace u v p (c • x) x,eval_scale,Pi.smul_apply]

theorem extend_guard (g : Certified W R) (hu : Bound W r u) :
    extend hW R u ∈ tail P .even (W:ℤ) r (out u) := by
  apply local_tail
  intro w
  exact ⟨_,estimate hW (cutoff I W (out u) w.length) g hu,rfl⟩

def series (g : Certified W R) : Series P W where
  U := extend hW R
  zero := by
    funext w
    change R [] w = 0
    rw [g.nil]
    rfl
  estimate := fun hu => extend_guard hW g hu
  slot u v p := ⟨{
      toFun x := extend hW R (u++(p,x)::v)
      map_add' := extend_add hW R u v p
      map_smul' := extend_scale hW R u v p },
      fun _ _ => rfl⟩

#print axioms replace
#print axioms extend_add
#print axioms extend_scale
#print axioms extend_guard
#print axioms series
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
