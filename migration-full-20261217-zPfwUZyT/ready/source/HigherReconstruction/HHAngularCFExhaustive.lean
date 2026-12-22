import HigherReconstruction.HHAngularCFLive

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


variable [LinearOrder K] (o : Weight.Labels I) (P : Palette k I)
variable (j : Fin (b+1) → Key I) (w : Fin m → E P) (v : Measure K k b m)

/-- Sum over all edge sets of top dimension and all colourings, with
τ applied by explicit sequential differentiation to every one. -/
def exhaustive : Exterior k I :=
  ∑ s : Top b m, ∑ c : Colour b m I, ordered P c o j w v s

theorem sum_eq : exhaustive o P j w v = Unsuspend.sum9 o P j w v := by
  let q := fun t : Top b m × Colour b m I => binds (frame t.1) t.2 (profile j)
  let f := fun t : Top b m × Colour b m I => ordered P t.2 o j w v t.1
  have e : (∑ t,f t) = exhaustive o P j w v := Fintype.sum_prod_type f
  rw [← e,← Fintype.sum_subtype_add_sum_subtype q f]
  have h : (∑ t : {t // ¬ q t}, f t.val) = 0 := by
    apply sum_eq_zero
    intro t _
    exact (ordered_eq P t.val.2 o j w v t.val.1).trans (if_neg t.property)
  rw [h,add_zero,Unsuspend.sum9]
  apply sum_congr rfl
  intro t _
  exact (ordered_eq P t.val.2 o j w v t.val.1).trans (if_pos t.property)

def rows (vol : Volumes K k) : Grid.Table P
  | [] => 0
  | a::l => fun ws => P.basic.repr (exhaustive o P (b:=l.length) (a::l).get ws.get
      (vol l.length ws.length))

theorem rows_eq (vol : Volumes K k) : rows o P vol = Unsuspend.row9 o P vol := by
  funext js ws
  cases js with
  | nil => rfl
  | cons a l => simp only [rows,Unsuspend.row9,sum_eq]

open Grid.Sym.Power
variable (A : Star.Analytic K k)

/-- The zero-aerial term does not arise from the oriented chart integral. -/
def U : Grid.Table P := fun js =>
  if js = [] then Unsuspend.μ P
  else (js.length.factorial:k)⁻¹ •
    rowMap (rows o P A.volumes) js.length (polarized k js.get).val

theorem component_eq : U o P A = Unsuspend.component A o P := by
  funext js
  by_cases h : js = []
  · subst js; rw [U,if_pos rfl,Unsuspend.zero_component]
  have p := Unsuspend.invariant_component A o P js.get (List.length_pos_iff.mpr h)
  rw [List.ofFn_get] at p
  rw [U,if_neg h,rows_eq,p]

/-- Actual real CF chart (or its scalar extension): the only external
polynomial identity uses the full τ-product evaluated at each colouring.
There are no coefficient choices inside this implication. -/
def ChartIdentity : Prop := Unsuspend.Seven (Grid.CFSource.B o k) (U o P A)

theorem chart_iff : ChartIdentity o P A ↔ A5 A o P := by
  rw [ChartIdentity,component_eq]
  exact Unsuspend.dictionary A o P

#print axioms sum_eq
#print axioms rows_eq
#print axioms component_eq
#print axioms chart_iff
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
