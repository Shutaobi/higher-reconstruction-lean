import HigherReconstruction.DiagonalSection31CFFirstNativeCutSector31
import HigherReconstruction.OddRoofFunctional

/-! Collapse an actual binary multiplication column at a native ordered
cut. Both unsuspended degree changes of the surrounding row stay the
same; nothing is inferred for a label outside the actual product support. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular
variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem printedCFFirstNativeMuCutChanges31 {w l r : List (P.S × ℤ)}
    {a b z y : P.S × ℤ}
    (hc : (l,[a,b],r) ∈ allCuts w) (hz : z ∈ (mu₁ P [a,b]).support) :
    Taylor.changeInt P true w y = Taylor.changeInt P true (l ++ z::r) y ∧
    Taylor.changeExt P w y = Taylor.changeExt P (l ++ z::r) y := by
  obtain ⟨hi,he⟩ := Taylor.Prism.product_changes P hz
  have hs : degree (Taylor.internal P true) [a,b] = Taylor.internal P true z :=
    (sub_eq_zero.mp hi).symm
  have hr : degree (Taylor.internal P true) (z::r) =
      Taylor.internal P true z + degree (Taylor.internal P true) r := rfl
  have hd : degree (Taylor.internal P true) w =
      degree (Taylor.internal P true) (l ++ z::r) := by
    rw [← cuts_eq hc]
    simp only [degree_append,hs,hr]
  refine ⟨by rw [Taylor.changeInt,Taylor.changeInt,hd],?_⟩
  have hc' := (printedCFFirstNativeCutSector31 P (z:=z) (z':=z) (y:=y) (y':=y)
    hc rfl rfl).2
  simpa only [he,zero_add] using hc'

#print axioms printedCFFirstNativeMuCutChanges31
end HigherReconstruction.ContactFormal.HKR.CF
