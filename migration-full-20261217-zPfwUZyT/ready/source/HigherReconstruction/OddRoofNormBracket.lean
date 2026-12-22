import HigherReconstruction.OddRoofNormQ2
import HigherReconstruction.OddRoofSymFaces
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

namespace Sym
open Equiv
variable {n : ℕ} {i j u₀ v₀ : Fin n} {π : Equiv.Perm (Fin n)}
  {d : Fin n → ℤ} {X : Fin n → Key I} {R : Table P}


namespace Norm
open Submodule
variable {V A : Type} [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]


def shifted (B : Binary k V A) : Binary k V A :=
  fun p q => Weight.χ k (p-1) • B p q

theorem shift_rule (B : Binary k V A)
    (e : ∀ (p q : ℤ) (x y : V), B p q x y = -(Weight.χ k (p*q) • B q p y x)) :
    Symmetry (shifted B) := by
  intro p q x y
  have h : -(Weight.χ k (p-1) * Weight.χ k (p*q)) =
      Weight.χ k ((p-1)*(q-1)) * Weight.χ k (q-1) := by
    rw [← Weight.sign_sum,← Weight.sign_step,← Weight.sign_sum]
    apply Weight.sign_congr
    rw [show p-1+p*q+1 = (p-1)*(q-1)+(q-1)+2*p by ring]
    omega
  simp only [shifted,LinearMap.smul_apply]
  rw [e p q,smul_neg,smul_smul,smul_smul,← neg_smul,h]

def poly (k : Type) [Field k] (o : Weight.Labels I) : Binary k (LP k I) (LP k I) :=
  shifted (Weight.br o)

def cochain (P : Palette k I) : Binary k (Arrays P) (Arrays P) :=
  shifted (bracketL (Unfold.wt false P.g))

theorem poly_symmetric (k : Type) [Field k] (o : Weight.Labels I) :
    Symmetry (poly k o) := shift_rule _ (Weight.skew o)

theorem cochain_symmetric (P : Palette k I) :
    Symmetry (cochain P) := by
  apply shift_rule
  intro p q x y
  rw [bracketL_eval,bracketL_eval]
  exact Taylor.skew _ _ _ _ _

theorem poly_eval (o : Weight.Labels I) (x y : Letter k I) :
    poly k o x.1 y.1 x.2 y.2 = (combine o x y).2 := rfl

theorem cochain_eval (P : Palette k I) (p q : ℤ) (x y : Arrays P) :
    cochain P p q x y = Weight.χ k (p-1) • br P .even p q x y := by
  rw [cochain,shifted,LinearMap.smul_apply,LinearMap.smul_apply,bracketL_eval]
  rfl

variable [CharZero k]

theorem Q₂_poly (o : Weight.Labels I) (x y : Letter k I) :
    Q₂ (poly k o) (poly_symmetric k o) (invariant x.1 y.1 x.2 y.2) =
      (combine o x y).2 := (Q₂_on_pair _ _ _ _ _ _).trans (poly_eval o x y)

theorem Q₂_outside (R : Table P) (js ks : List (Key I)) :
    Q₂ (cochain P) (cochain_symmetric P)
      (invariant (index js) (index ks) (R js) (R ks)) = outside R js ks :=
  (Q₂_on_pair _ _ _ _ _ _).trans (cochain_eval P _ _ _ _)

#print axioms shift_rule
#print axioms poly_symmetric
#print axioms cochain_symmetric
#print axioms Q₂_poly
#print axioms Q₂_outside
end Norm
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
