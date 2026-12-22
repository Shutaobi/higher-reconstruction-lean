import HigherReconstruction.DiagonalAngularFaceCensus
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace FaceCensus
variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Linear rank test on a product face. Matrix rows are selected
angle forms and columns are product tangent axes. This is purely the
wedge/dimension vanishing, before taking any face integral. -/
theorem degree_vanish (M : Matrix N N K) (r c : N → Bool)
    (dim : Fintype.card {i // r i = true} ≠ Fintype.card {j // c j = true})
    (zero : ∀ i j, r i ≠ c j → M i j = 0) : M.det = 0 := by
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have bad : ∃ j, r (σ j) ≠ c j := by
    by_contra h
    have same (j : N) : r (σ j) = c j :=
      Classical.byContradiction fun h' => h ⟨j,h'⟩
    let e : {j // c j = true} ≃ {i // r i = true} :=
      { toFun := fun j => ⟨σ j,(same j).trans j.property⟩
        invFun := fun i => ⟨σ.symm i,by rw [← same,Equiv.apply_symm_apply]; exact i.property⟩
        left_inv := fun j => Subtype.ext (σ.symm_apply_apply j)
        right_inv := fun i => Subtype.ext (σ.apply_symm_apply i) }
    exact dim (Fintype.card_congr e).symm
  obtain ⟨j,hj⟩ := bad
  have q : (∏ i, M (σ i) i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (zero (σ j) j hj)
  rw [q,smul_zero]

/-- Reindexing determinant rows to the deleted-edge graph brings the
same source-specific cross-block premise, not a new weight assumption. -/
theorem actual_degree_vanish {b m : ℕ} (G : Codim b m)
    (A : Finset (Fin (b+1))) (L : Finset (Fin m))
    (rows : Matrix G.arcs G.arcs K) (col : G.arcs → Bool)
    (hd : (internal G A L).card ≠ Fintype.card {i // col i = true})
    (cross : ∀ (i j : G.arcs),
      decide (i.val.1 ∈ A ∧ inside A L i.val.2) ≠ col j → rows i j = 0) :
    rows.det = 0 := by
  apply degree_vanish rows (fun i => decide (i.val.1 ∈ A ∧ inside A L i.val.2)) col _ cross
  let e : {i : G.arcs // decide (i.val.1 ∈ A ∧ inside A L i.val.2) = true} ≃
      ↥(internal G A L) :=
    { toFun i := ⟨i.val.val,Finset.mem_filter.mpr
      ⟨i.val.property,of_decide_eq_true i.property⟩⟩,
      invFun i := ⟨⟨i.val,(Finset.mem_filter.mp i.property).1⟩,
      decide_eq_true (Finset.mem_filter.mp i.property).2⟩,
      left_inv _ := rfl,
      right_inv _ := rfl }
  rw [Fintype.card_congr e,Fintype.card_coe]
  exact hd

#print axioms degree_vanish
#print axioms actual_degree_vanish
end FaceCensus

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

