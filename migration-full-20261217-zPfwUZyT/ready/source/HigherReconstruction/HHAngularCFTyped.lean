import HigherReconstruction.HHAngularCFGersten
import HigherReconstruction.HHAngularCFTop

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


namespace Unsuspend
variable {S : Type} (g : S → ℤ)


abbrev susp (P : Palette k I) : E P → ℤ := wt false P.g

def μ (P : Palette k I) : Arrays P
  | [x,y] => P.basic.repr (P.basic x * P.basic y)
  | _ => 0

theorem multiplication (P : Palette k I) :
    move (susp P) (Taylor.mu₀ P) = μ P := by
  change shunt _ _ = _
  funext w
  match w with
  | [] | [_] | _::_::_::_ => simp [shunt,Taylor.mu₀,μ]
  | [x,y] =>
    simp only [shunt,Taylor.mu₀,μ,twist,List.length_nil,List.length_cons,Nat.cast_succ,
      Nat.cast_zero,zero_add,mul_one,add_zero,mul_zero,susp,← mul_smul]
    have h (a : ℤ) : koszulSign k a * koszulSign k a = 1 := Weight.sign_square a
    rw [h,one_smul]

theorem differential {f : Arrays P} {p : ℤ} (gf : ArrayGraded (susp P) p f) :
    move (susp P) (dAt P .even p f) =
      -Q₂ (susp P) 1 p (μ P) (move (susp P) f) := by
  have h : ArrayGraded (susp P) 1 (Taylor.mu₀ P) := by
    rw [← Taylor.dg₀_m]
    exact (Taylor.dg₀ P).grade
  have a := move_bracket h gf
  rw [multiplication,show Weight.χ k (1-1) = 1 by rfl,one_smul] at a
  simp only [dAt,Taylor.Prism.raw,Taylor.δ_eval,Taylor.dg₀_m,Taylor.differential]
  exact a

def Typed (R : Grid.Table P) : Prop :=
  ∀ js, ArrayGraded (susp P) (Grid.index js) (R js)

variable [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

theorem top_tail (W : ℕ) (js : List (Weight.Key I)) :
    Grid.Sym.average (top o P A.volumes) js ∈
      tail P .even (W:ℤ) (Grid.depth W js) (Grid.index js) := by
  rw [← all_slots A o P,← selected_eq A o P]
  induction js using List.ofFnRec with
  | h n X =>
    rw [Grid.Sym.average_at]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ ?_)
    intro π _
    have e := π.ofFn_comp_perm X
    have y := (Cubic.selected A o P).program.estimate o W (List.ofFn (X ∘ π))
    rw [Grid.depth,Grid.index,(e.map (Weight.wt W)).sum_eq,(e.map (fun j => Grid.deg j-1)).sum_eq] at y
    exact Submodule.smul_mem _ _ y

theorem top_typed : Typed (Grid.Sym.average (top o P A.volumes)) :=
  fun js => tail_grade P (top_tail A o P 2 js)

variable {P} {R : Grid.Table P}

theorem outside (hR : Typed R) (js ks : List (Weight.Key I)) :
    move (susp P) (Grid.outside R js ks) =
      -Q₂ (susp P) (Grid.index js) (Grid.index ks)
        (move (susp P) (R js)) (move (susp P) (R ks)) :=
  move_bracket (hR js) (hR ks)

#print axioms multiplication
#print axioms differential
#print axioms top_tail
#print axioms top_typed
#print axioms outside
end Unsuspend
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
