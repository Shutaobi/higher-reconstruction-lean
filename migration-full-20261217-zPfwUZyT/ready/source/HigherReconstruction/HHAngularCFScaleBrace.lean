import HigherReconstruction.HHAngularCFOperators

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration


namespace ChartScale
variable (t : kˣ)

/- The inverse-angle factor at top dimension.  Formula (9) displays
bare dφ; the calculation of U₁ on p.30 displays (2π)^{-m}.  This
conversion applies to every term of (7), including its µ terms. -/
def dimension (a m : ℕ) : ℤ := 2 * (a:ℤ) + (m:ℤ) - 2

def factor (a m : ℕ) : k := (t:k) ^ dimension a m

def boundary (n m : ℕ) : k := (t:k) ^ (2*(n:ℤ)+(m:ℤ)-3)

theorem factor_nonzero (a m : ℕ) : factor t a m ≠ 0 := zpow_ne_zero _ t.ne_zero

theorem boundary_nonzero (a m : ℕ) : boundary t a m ≠ 0 := zpow_ne_zero _ t.ne_zero

theorem multiplication : factor t 0 2 = 1 := by
  rw [factor,show dimension 0 2 = 0 by decide,zpow_zero]

variable {S : Type} (a b : ℕ)

def dial (f : Taylor.Co k S) : Taylor.Co k S :=
  fun w => factor t a w.length • f w

theorem face (l q r : List S) :
    factor t b q.length * factor t a (l.length + (r.length + 1)) =
    boundary t (a+b) (l++(q++r)).length := by
  rw [factor,factor,boundary,← zpow_add₀ t.ne_zero]
  congr 1
  simp only [dimension,List.length_append,Nat.cast_add,Nat.cast_one]
  omega

theorem insertion (l q r : List S) (f h : Taylor.Co k S) :
    Finsupp.linearCombination k (fun x => dial t a f (l++x::r)) (dial t b h q) =
      boundary t (a+b) (l++(q++r)).length •
        Finsupp.linearCombination k (fun x => f (l++x::r)) (h q) := by
  rw [← face t a b l q r]
  simp only [dial,List.length_append,List.length_cons,map_smul,
    Finsupp.linearCombination_apply,Finsupp.sum,smul_sum]
  apply sum_congr rfl
  intro x _
  rw [smul_comm (h q x),mul_smul]

theorem brace (g : S → ℤ) (f h : Taylor.Co k S) (p : ℤ) (w : List S) :
    Taylor.brace g (dial t a f) [(p,dial t b h)] w =
      boundary t (a+b) w.length • Taylor.brace g f [(p,h)] w := by
  simp only [Taylor.brace,Taylor.aux,List.smul_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,q,r⟩ v
  simp only [Function.comp_apply,insertion]
  rw [Taylor.cuts_eq v,smul_comm]

theorem bracket (g : S → ℤ) (f h : Taylor.Co k S) (p q : ℤ) (w : List S) :
    Taylor.bracket g p q (dial t a f) (dial t b h) w =
      boundary t (a+b) w.length • Taylor.bracket g p q f h w := by
  simp only [Taylor.bracket,Pi.sub_apply,Pi.smul_apply,brace,add_comm b a,smul_sub]
  rw [smul_comm (koszulSign k _)]

variable (P : Palette k I)

theorem unit_dial : dial t 0 (Taylor.mu₀ P) = Taylor.mu₀ P := by
  funext w
  match w with
  | [] | [_] | _::_::_::_ => simp only [dial,Taylor.mu₀,smul_zero]
  | [x,y] => rw [dial,show [x,y].length = 2 from rfl,multiplication,one_smul]

theorem differential (p : ℤ) (f : Arrays P) (w : List (E P)) :
    dAt P .even p (dial t a f) w = boundary t a w.length • dAt P .even p f w := by
  have h := bracket t 0 a (wt false P.g) (Taylor.mu₀ P) f 1 p w
  rw [unit_dial,zero_add] at h
  simp only [dAt,Taylor.Prism.raw,Taylor.δ_eval,Taylor.dg₀_m,Taylor.differential]
  exact h

#print axioms factor_nonzero
#print axioms boundary_nonzero
#print axioms multiplication
#print axioms face
#print axioms insertion
#print axioms brace
#print axioms bracket
#print axioms unit_dial
#print axioms differential
end ChartScale
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
