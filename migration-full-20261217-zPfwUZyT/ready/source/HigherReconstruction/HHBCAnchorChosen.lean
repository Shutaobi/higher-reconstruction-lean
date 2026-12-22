import HigherReconstruction.HHBCAnchorPacket
import HigherReconstruction.DiagonalChosenGeneratorDescent
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation Characteristic.Unfold HHBarMap
universe u
variable {k A B O : Type u} [Field k] {H : Incidence A O} {t e : O} {N : ℕ}
  {g : A → ℤ} {a : B → ℤ}
  (P : AnchoredArrow k A B H t) (C : TwoGeneration k A N)
  (L : Layout O N) (forgetShift : O → O)
def attachCells : ChosenGenerator k A B N H t := ⟨P.base,P.source,C,P.arrow,P.inverse⟩
theorem attachCells_valid (h : P.Valid g a) (ch : L.Chosen forgetShift e t)
    (inc : L.Diagram H C) (cv : C.Valid P.base g (fun _ => 0)) :
    (attachCells P C).Valid L forgetShift e g a :=
  ⟨ch,inc,cv,h.minimal,h.curved_zero,h.target_grade,h.target_square,h.arrow_zero,
    h.arrow_grade,h.chain,h.inverse⟩
#print axioms attachCells_valid
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
