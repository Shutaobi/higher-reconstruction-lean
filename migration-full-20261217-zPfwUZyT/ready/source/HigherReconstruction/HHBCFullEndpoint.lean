import HigherReconstruction.HHBCChosenGood
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SideData
open BarTriangular BarVariation BarCoderivation
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open DiagonalEnriched DiagonalClasses
open Characteristic.K Characteristic.K.Axis.Residual
open scoped Classical
universe u w
variable {k : Type u} [Field k] {I : Type w} [Fintype I]
  {J : ℤ → Type} [∀ n, Fintype (J n)]
  {b : I → P k I} {m : Ops k (Sigma J)} {F : Rows k I (Sigma J)}
set_option maxHeartbeats 1000000

namespace ChosenContraction
variable (D : ChosenContraction b F)

/-- The readout of the specified minimal arrow in the original frame.
The two maps are the given Taylor class map and the chosen reverse unary
on the quotient, without changing either endpoint. -/
def endpoint (t : Taylor b false (susp J) m F) (hm : Minimal (susp J) m)
    (n : ℤ) : (J n → k) ≃ₗ[k] H (KoszulC b) n :=
  { t.onClasses hm n with
    invFun := D.onH n
    left_inv := by intro x; rw [D.forwardClass t hm]; exact D.left n x
    right_inv := by intro x; rw [D.forwardClass t hm]; exact D.right n x }

theorem endpoint_forward (t : Taylor b false (susp J) m F) (hm : Minimal (susp J) m)
    (n : ℤ) (x : J n → k) :
    D.endpoint t hm n x = cls (KoszulC b) n (D.sec n x) := by
  change t.onClasses hm n x = _
  rw [D.forwardClass t hm]; rfl

/-- The supplied reverse Taylor unary must be the projection of this
very contraction, as maps on the literal ordinary End complex. -/
theorem endpoint_reverse (t : Taylor b false (susp J) m F) (hm : Minimal (susp J) m)
    (G₁ : ∀ n, (KoszulC b).X n →ₗ[k] (J n → k))
    (same : ∀ n, G₁ n = D.proj n) (n : ℤ) (x : cycles (KoszulC b) n) :
    (D.endpoint t hm n).symm (cls (KoszulC b) n x) = G₁ n x.val := by
  change D.onH n (cls (KoszulC b) n x) = _
  rw [same]; rfl

theorem endpoint_unit (t : Taylor b false (susp J) m F) (hm : Minimal (susp J) m)
    (j : J 0) (h : UnitRows (⟨0,j⟩ : Sigma J) F)
    (unit : cycles (KoszulC b) 0) (hu : unit.val = (HExt.model b false).u) :
    D.endpoint t hm 0 (Pi.single j 1) = cls (KoszulC b) 0 unit := by
  rw [D.endpoint_forward t hm]
  congr 1
  apply Subtype.ext
  apply into_inj b false 0
  rw [D.forward, h.1, hu, into_unit]

#print axioms endpoint_forward
#print axioms endpoint_reverse
#print axioms endpoint_unit
end ChosenContraction
end HigherReconstruction.ContactDescent.Small.SideData
end
