import HigherReconstruction.DiagonalAngularFaceOrientationRows
import HigherReconstruction.HHAngularCFPointed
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

/-- Exactly the graph incidence hypotheses of CF A.5, with one fewer
edge than their top-dimensional operator graphs (A.6 Stokes graphs). -/
structure Codim (b m : ℕ) where
  arcs : Finset (Arc b m)
  dimension_pos : 0 < Fintype.card (Slot b m)
  card : arcs.card + 1 = Fintype.card (Slot b m)
  proper : ∀ a ∈ arcs, a.2 ≠ .inl a.1

def erase (T : Top b m) (e : Arc b m) (he : e ∈ T.val) : Codim b m where
  arcs := T.val.erase e
  dimension_pos := by
    rw [Angle.dimension,← T.property.1]
    exact Finset.card_pos.mpr ⟨e,he⟩
  card := by rw [Finset.card_erase_add_one he,Angle.dimension,T.property.1]
  proper := fun a h => T.property.2 a (Finset.mem_of_mem_erase h)

def inside (A : Finset (Fin (b+1))) (L : Finset (Fin m)) (v : Vertex b m) : Prop :=
  match v with | .inl i => i ∈ A | .inr j => j ∈ L
instance (A : Finset (Fin (b+1))) (L : Finset (Fin m)) : DecidablePred (inside A L) :=
  fun v => match v with
    | .inl i => inferInstanceAs (Decidable (i ∈ A))
    | .inr i => inferInstanceAs (Decidable (i ∈ L))

def internal (G : Codim b m) (A : Finset (Fin (b+1))) (L : Finset (Fin m)) :=
  G.arcs.filter fun a => a.1 ∈ A ∧ inside A L a.2

def outgoing (G : Codim b m) (A : Finset (Fin (b+1))) :=
  G.arcs.filter fun a => a.1 ∈ A

def val (G : Codim b m) (i : Fin (b+1)) :=
  (G.arcs.filter (fun a => a.1 = i)).card

def Pure (G : Codim b m) : Prop := ∀ e ∈ G.arcs, ∃ j, e.2 = .inr j

def Closed (G : Codim b m) (A : Finset (Fin (b+1))) (L : Finset (Fin m)) : Prop :=
  ∀ a ∈ G.arcs, a.1 ∈ A → inside A L a.2

theorem qualified_pure {T : Top b m} (ht : Cubic.Eligible (frame T))
    {e : Arc b m} (he : e ∈ T.val) : Pure (erase T e he) := by
  intro a ha
  let i := (number T).symm ⟨a,Finset.mem_of_mem_erase ha⟩
  have h := ht.target i
  have hd : (frame T).dst i = a.2 := congrArg (fun v : T.val => v.val.2)
    ((number T).apply_symm_apply ⟨a,Finset.mem_of_mem_erase ha⟩)
  rw [hd] at h
  exact h

theorem pure_interior (G : Codim b m) (h : Pure G) (A : Finset (Fin (b+1))) :
    internal G A (∅ : Finset (Fin m)) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨q,hq⟩ := h a (Finset.mem_filter.mp ha).1
  have e := (Finset.mem_filter.mp ha).2.2
  simp [inside,hq] at e

theorem interior_degree_fail (G : Codim b m) (h : Pure G) (A : Finset (Fin (b+1)))
    (ha : 2 ≤ A.card) : (internal G A (∅ : Finset (Fin m))).card ≠ 2*A.card-3 := by
  rw [pure_interior G h A,Finset.card_empty]
  omega

theorem outgoing_card (G : Codim b m) (A : Finset (Fin (b+1))) :
    (outgoing G A).card = ∑ i ∈ A, val G i := by
  exact (Finset.sum_card_fiberwise_eq_card_filter G.arcs A Prod.fst).symm

theorem closed_internal (G : Codim b m) (A : Finset (Fin (b+1))) (L : Finset (Fin m))
    (hc : Closed G A L) : internal G A L = outgoing G A := by
  ext a
  simp only [internal,outgoing,Finset.mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hc a h.1 h.2⟩⟩

theorem cubic_valence_bound (G : Codim b m) (h : ∀ i, 3 ≤ val G i)
    (A : Finset (Fin (b+1))) (L : Finset (Fin m)) (hc : Closed G A L)
    (hd : (internal G A L).card = 2*A.card + L.card - 2) (ha : 0 < A.card) :
    A.card + 2 ≤ L.card := by
  have q := Finset.sum_le_sum (s:=A) (fun i _ => h i)
  rw [Finset.sum_const,nsmul_eq_mul,← outgoing_card,← closed_internal G A L hc,hd] at q
  change A.card * 3 ≤ 2*A.card + L.card - 2 at q
  omega

theorem ground_only (G : Codim b m) (L : Finset (Fin m))
    (hd : (internal G (∅ : Finset (Fin (b+1))) L).card = L.card - 2)
    (hL : 2 ≤ L.card) : L.card = 2 := by
  have hn : internal G (∅ : Finset (Fin (b+1))) L = ∅ := by simp [internal]
  rw [hn,Finset.card_empty] at hd
  omega

#print axioms erase
#print axioms qualified_pure
#print axioms interior_degree_fail
#print axioms outgoing_card
#print axioms cubic_valence_bound
#print axioms ground_only
end FaceCensus

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

