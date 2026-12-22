import HigherReconstruction.DiagonalAngularFaceDegree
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
open Motion.Stokes.Configuration

def starArc (i : Fin (b+1)) : Fin m ↪ Arc b m :=
  ⟨fun j => (i,.inr j),fun _ _ h => Sum.inr.inj (congrArg Prod.snd h)⟩

theorem pure_inner_ground (G : Codim b m) (h : Pure G)
    (i : Fin (b+1)) (L : Finset (Fin m)) :
    internal G {i} L ⊆ L.map (starArc i) := by
  intro a ha
  obtain ⟨j,hj⟩ := h a (Finset.mem_filter.mp ha).1
  have ⟨hi,hl⟩ := (Finset.mem_filter.mp ha).2
  have e : a.1 = i := Finset.mem_singleton.mp hi
  have hjL : j ∈ L := by simpa [inside,hj] using hl
  exact Finset.mem_map.mpr ⟨j,hjL,Prod.ext e.symm hj.symm⟩

/-- A nonzero-degree candidate with one collapsing aerial is already
the literal one-aerial star on every clustered ground target. There
is no smaller choice of grounds or extra analytic inner weight. -/
theorem single_inner_star (G : Codim b m) (h : Pure G)
    (i : Fin (b+1)) (L : Finset (Fin m))
    (hd : (internal G {i} L).card = L.card) :
    internal G {i} L = L.map (starArc i) := by
  apply Finset.eq_of_subset_of_card_le (pure_inner_ground G h i L)
  rw [Finset.card_map,hd]

theorem single_inner_min (G : Codim b m) (i : Fin (b+1)) (L : Finset (Fin m))
    (hv : ∀ i, 3 ≤ val G i) (hc : Closed G {i} L)
    (hd : (internal G {i} L).card = L.card) : 3 ≤ L.card := by
  have ht : (internal G {i} L).card = 2*({i} : Finset (Fin (b+1))).card + L.card - 2 := by
    simpa using hd
  simpa using cubic_valence_bound G hv {i} L hc ht (by simp)

theorem pure_global_bound (G : Codim b m) (hv : ∀ i, 3 ≤ val G i) :
    b+4 ≤ m := by
  have d := outgoing_card G Finset.univ
  have hg : outgoing G Finset.univ = G.arcs := by simp [outgoing]
  rw [hg] at d
  have s := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (b+1)))) (fun i _ => hv i)
  rw [Finset.sum_const,← d,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at s
  have e := G.card
  rw [Angle.dimension] at e
  change (b+1)*3 ≤ G.arcs.card at s
  omega

#print axioms pure_inner_ground
#print axioms single_inner_star
#print axioms single_inner_min
#print axioms pure_global_bound
end FaceCensus

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

