import HigherReconstruction.DiagonalAngularStarCount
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

namespace Occurrence
variable {P : Palette k I} {j : Weight.Key I} {G : Decorated P 0 n}

private theorem equal_graph {H L : Graph 0 n} (a : H.src = L.src) (b : H.dst = L.dst) :
    H = L := by
  cases H
  cases L
  cases a
  cases b
  rfl

omit [CharZero k] in
theorem align (π : Equiv.Perm (Slot 0 n)) (h : shifted π = G.toGraph) :
    (permute G π.symm).toGraph = graph n := by
  apply equal_graph
  · funext e
    change G.src (π.symm e) = _
    rw [← h]
    exact Subsingleton.elim (α:=Fin 1) _ _
  · funext e
    change G.dst (π.symm e) = _
    rw [← h]
    change (graph n).dst (π (π.symm e)) = _
    rw [Equiv.apply_symm_apply]

omit [CharZero k] in
theorem forced_inputs (h : G.toGraph = graph n) :
    G.incomingOrder = inputs n := by
  funext t
  have at_t (e : Slot 0 n) : e ∈ G.incomingOrder t ↔ e ∈ inputs n t := by
    rw [G.incidence,h,incidence]
  cases t with
  | inl i =>
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e
    rw [at_t]
    exact List.not_mem_nil
  | inr i =>
    have eq (e : Slot 0 n) : e ∈ G.incomingOrder (.inr i) ↔ e = .inr i :=
      (at_t e).trans List.mem_singleton
    have d := G.distinct (.inr i)
    cases hL : G.incomingOrder (.inr i) with
    | nil =>
      have e := (eq (.inr i)).mpr rfl
      rw [hL] at e
      exact (List.not_mem_nil e).elim
    | cons e l =>
      have he := (eq e).mp (hL.symm ▸ List.mem_cons_self)
      subst e
      rw [hL,List.nodup_cons] at d
      have z : l = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro f hf
        have ef := (eq f).mp (by rw [hL];exact List.mem_cons_of_mem _ hf)
        exact d.1 (ef ▸ hf)
      rw [z]
      rfl

def canonical (j : Weight.Key I) (G : Decorated B 0 n) :=
  decoration B (Tau.flags B G) (Cut.reorderEuler o j)

/-- Binding controls the arrows and incidence but cannot force an
arbitrarily chosen scalar or a multiplication order. These two are
precisely the conventions left after the orientation is fixed. -/
def Conventions (j : Weight.Key I) (G : Decorated B 0 n) : Prop :=
  G.order = vertexOrder n ∧ G.prefactor = (canonical B o j G).prefactor

omit [CharZero k] in
private theorem equal_decorated {H L : Decorated P 0 n} (a : H.toGraph = L.toGraph)
    (b : H.label = L.label) (c : H.incomingOrder = L.incomingOrder)
    (d : H.order = L.order) (e : H.prefactor = L.prefactor) : H = L := by
  cases H
  cases L
  cases a
  cases b
  cases c
  cases d
  cases e
  rfl

omit [CharZero k] in
theorem criterion (h : G.toGraph = graph n) (g : Binding (fun _ => j) G) :
    G = canonical P o j G ↔ Conventions P o j G := by
  constructor
  · intro eq
    exact ⟨congrArg Decorated.order eq,congrArg Decorated.prefactor eq⟩
  · rintro ⟨a,b⟩
    exact equal_decorated h (funext (colours g)) (forced_inputs h) a b

#print axioms align
#print axioms forced_inputs
#print axioms criterion
end Occurrence

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

