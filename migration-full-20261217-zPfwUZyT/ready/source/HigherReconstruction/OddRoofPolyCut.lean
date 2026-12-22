import HigherReconstruction.OddRoofPolyRecover
import HigherReconstruction.OddRoofPolyScalarRows
import HigherReconstruction.DiagonalNormalCutApi
/-! The mixed Laurent coefficients are the whole restricted small
complex, degree by degree. The comparison uses no graph identities. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
open Finset MvPowerSeries
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ExteriorFiniteBasis
variable {k I : Type} [Field k] 
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.Series (Poly)
variable [Fintype I] [DecidableEq I] {n : ℕ}


variable [CharZero k] (z : Labels I)

def forward (W : ℕ) (r d : ℤ) :
    space k I W (d-1) r →ₗ[k] (Cut.tailSource k I W r).X d where
  toFun x a := ⟨rows z x a,(Cut.sourcePart_iff _).mpr
    ⟨fun _ m => rows_width z x a m,fun _ => rows_mask z x a⟩⟩
  map_add' x y := funext fun a => Subtype.ext (rows_add z x a y)
  map_smul' c x := funext fun a => Subtype.ext (rows_scale z x a c)

theorem forward_inj (W : ℕ) (r d : ℤ) :
    Function.Injective (forward (k:=k) z W r d) := by
  intro x y h
  exact inject_rows z (funext fun a => congrArg Subtype.val (congrFun h a))

theorem forward_onto (W : ℕ) (r d : ℤ) :
    Function.Surjective (forward (k:=k) z W r d) := by
  intro y
  let Y : ℤ → Rows k I d := fun a => (y a).val
  have hy : Aligned W r Y :=
    ⟨fun a => ((Cut.sourcePart_iff _).mp (y a).property).1,
      fun a => ((Cut.sourcePart_iff _).mp (y a).property).2⟩
  obtain ⟨x,hx⟩ := restore z hy
  exact ⟨x,funext fun a => Subtype.ext (congrFun hx a)⟩

def cutEquiv (W : ℕ) (r d : ℤ) :
    space k I W (d-1) r ≃ₗ[k] (Cut.tailSource k I W r).X d :=
  LinearEquiv.ofBijective (forward z W r d) ⟨forward_inj z W r d,forward_onto z W r d⟩

theorem cut_read (W : ℕ) (r d : ℤ) (x : space k I W (d-1) r) (a : ℤ) :
    (cutEquiv z W r d x a).val = rows z x a := rfl

theorem cut_scalar {W : ℕ} (hW : 3 < W) (f : MvPowerSeries I k)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) (a : ℤ) (m : Cell I n) :
    ((cutEquiv z W 1 2 (scalarIn hW f hf) a).val n).val m =
      if a = -(n:ℤ) ∧ m.count none=0 then
        (-coeff (idx m) f) • (period k 1 • (1 : Exterior k I)) else 0 :=
  scalar_rows z hW f hf a m

theorem cut_diff (W : ℕ) (r d : ℤ) (x : space k I W (d-1) r) :
    (Cut.tailSource k I W r).d d (cutEquiv z W r d x) = 0 := rfl

#print axioms forward_inj
#print axioms forward_onto
#print axioms cutEquiv
#print axioms cut_read
#print axioms cut_scalar
#print axioms cut_diff
end HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
