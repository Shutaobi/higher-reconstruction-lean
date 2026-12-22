import HigherReconstruction.HHAngularCFIntrinsicRead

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



namespace Cross
namespace Matrix
namespace Intrinsic
open Grid.Sym Grid.Sym.Power Grid.Sym.Power.Slice
open Unsuspend (susp ordinaryBrace gersten)


/-- Intrinsic CF equation (7): no enumeration of shuffles or ordered
words. On the left we use the true two-block invariant tensor; on the
right we use the signed insertion coderivation on the same invariant
tensor, in the opposite source convention to the shifted dg bracket. -/
def Seven (R : Grid.Table P) (o : Weight.Labels I) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ z : Inv k I n, Supported (fun j => 0 ≤ j.r) z →
    ∀ w : List (E P), (∀ x ∈ w,0 ≤ x.2) →
      targetRead R n z w = sourceRead R o n z w

theorem polarization (R : Grid.Table P) (o : Weight.Labels I) :
    Seven R o ↔ Unsuspend.Seven (Grid.CFSource.B o k) (Grid.Sym.average R) := by
  constructor
  · intro h n hn X hx w hw
    rw [← on_outputs,← on_inputs]
    exact h hn _ (polarized_supported k _ X hx) w hw
  intro h n hn z hz w hw
  let ρ := (LinearMap.proj w : Arrays P →ₗ[k] Letters k (E P))
  refine (on_tensors (fun j => 0 ≤ j.r) (ρ.comp (targetRead R n))
    (ρ.comp (sourceRead R o n))).mp ?_ z hz
  intro X hx
  change targetRead R n (polarized k X) w = sourceRead R o n (polarized k X) w
  rw [on_outputs,on_inputs]
  exact h hn X hx w hw

variable [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
def measured (L : SlotOrders) : Grid.Table P :=
  fun js => if js=[] then Unsuspend.μ P else matrixRows A o P L js

theorem mean (L : SlotOrders) :
    Grid.Sym.average (measured A o P L) = matrixComponent A o P L := by
  funext js
  rw [matrixComponent]
  split
  · subst js
    have eq : ([] : List (Key I)) = List.ofFn (fun i : Fin 0 => Fin.elim0 i) := by simp
    conv_lhs => rw [eq,Grid.Sym.average_at]
    simp [orientation,inversions,measured,Weight.χ]
  rename_i hj
  rw [← evaluate_fixed,evaluate_word,List.ofFn_get]
  conv => lhs; rw [← List.ofFn_get js,Grid.Sym.average_at]
  conv => rhs; rw [← List.ofFn_get js,Grid.Sym.average_at]
  congr 1
  apply sum_congr rfl
  intro π _
  rw [measured,if_neg]
  simp [List.length_pos_iff.mpr hj |>.ne']

/-- The only geometric identity needed on the polynomial subalgebra
uses the actual operator-weighted top graphs and the ordinary product. -/
theorem criterion {L : SlotOrders} (h : Orders L) :
    Seven (measured A o P L) o ↔ A5 A o P := by
  rw [polarization,mean]
  exact applied A o P h

#print axioms polarization
#print axioms mean
#print axioms criterion
end Intrinsic
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
