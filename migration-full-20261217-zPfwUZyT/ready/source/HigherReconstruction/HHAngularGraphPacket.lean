import HigherReconstruction.HHAngularGraphBidegree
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

variable {P : Palette k I}
namespace Decorated

variable (G : Decorated P b m)

theorem list_hits (t : Vertex b m) :
    (G.incomingOrder t).toFinset = Finset.univ.filter (fun e => G.dst e = t) := by
  ext e
  simp only [List.mem_toFinset,G.incidence,Finset.mem_filter,Finset.mem_univ,true_and]

theorem wedge_hom (x : Inputs (Vertex b m) k I) (d : Vertex b m → Pair)
    (h : ∀ t, Hom (x t) (d t)) (l : List (Vertex b m)) :
    Hom (Laurent.wedge P G.flags l x)
      (l.map (fun t => d t + ((G.incomingOrder t).map (fun e => (G.label e).shift)).sum)).sum := by
  induction l with
  | nil => exact Hom.unit
  | cons t l ih => exact (Hom.incoming P (h t) G.label (G.incomingOrder t)).mul ih

theorem count_hits (d : Vertex b m → Pair) :
    (G.order.map (fun t => d t + ((G.incomingOrder t).map (fun e => (G.label e).shift)).sum)).sum =
    (∑ t, d t) + ∑ i : Fin (b+1), ∑ e ∈ Finset.univ.filter (fun e => G.src e = i),
      (G.label e).shift := by
  rw [← List.sum_toFinset _ G.unique,G.complete,Finset.sum_add_distrib,
    Finset.sum_fiberwise,← Finset.sum_fiberwise Finset.univ G.dst (fun e => (G.label e).shift)]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [← List.sum_toFinset _ (G.distinct t),G.list_hits]

theorem packet_hom [LinearOrder K] (μ : Measure K k b m)
    (v : Vertex b m → P.S) (x : Inputs (Vertex b m) k I) (d : Vertex b m → Pair)
    (h : ∀ t, Hom (x t) (d t)) :
    Hom ((G.packet μ).apply P v x)
      ((∑ t, d t) + ∑ i : Fin (b+1), ∑ e ∈ Finset.univ.filter (fun e => G.src e = i),
        (G.label e).shift) := by
  rw [← G.count_hits d]
  exact (G.wedge_hom x d h G.order).scale _

end Decorated

#print axioms Decorated.count_hits
#print axioms Decorated.packet_hom

end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
