import HigherReconstruction.LBLiteral
import HigherReconstruction.HHBCCommonObjectwise

/-! Package the very same diagonal arrow with its two finite
mutual-generation witnesses. No use of equality up to isomorphism. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.AnchoredArrow
open BarTriangular BarVariation BarCoderivation HHBarMap
universe u
variable {k A B O : Type u} [Field k] {H : Incidence A O} {e t : O}
  {N : ℕ} (P : AnchoredArrow k A B H t) (cells : TwoGeneration k A N)

def insertCells : ChosenGenerator k A B N H t :=
  ⟨P.base,P.source,cells,P.arrow,P.inverse⟩

theorem exact_insert :
    let R := P.insertCells cells
    (⟨R.base,R.source,R.arrow,R.inverse⟩ : AnchoredArrow k A B H t) = P := rfl

theorem insert_valid (L : Layout O N) (F : O → O) {g : A → ℤ} {a : B → ℤ}
    (selected : L.Chosen F e t) (typed : L.Diagram H cells)
    (generated : cells.Valid P.base g (fun _ => 0)) (h : P.Valid g a) :
    (P.insertCells cells).Valid L F e g a :=
  ⟨selected,typed,generated,h.minimal,h.curved_zero,h.target_grade,h.target_square,
    h.arrow_zero,h.arrow_grade,h.chain,h.inverse⟩

theorem insert_change {K : Type u} [Field K] (σ : k →+* K) :
    (P.insertCells cells).change σ = (P.change σ).insertCells (cells.change σ) := rfl

#print axioms insertCells
#print axioms exact_insert
#print axioms insert_valid
#print axioms insert_change
end HigherReconstruction.ContactDescent.Small.SelectedCells.AnchoredArrow
end
