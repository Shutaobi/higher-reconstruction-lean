import HigherReconstruction.HHAngularGraphLevels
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
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)
namespace Ordinary
variable {d : ℤ} {p : Pair} {x : Exterior k I}


def used (a : Slot b m → Label I) (l : List (Slot b m)) :=
  (l.map (fun e => (a e).periods)).sum

theorem decrement (a : Label I) (h : p.1-p.2 = 2*d) :
    (p+a.shift).1 - (p+a.shift).2 = 2*(d-a.periods) := by
  cases a <;> simp only [Label.periods,Label.shift,Prod.fst_add,Prod.snd_add] <;> omega

theorem hit_data (P : Palette k I) (a : Slot b m → Label I) (l : List (Slot b m))
    (h : Hom x p) (c : p.1-p.2 = 2*d) (e : 0 ≤ d) :
    Level P (d-used a l) (Laurent.incoming P x (l.map fun i => (a i).hit k)) ∧
      (d < used a l → Laurent.incoming P x (l.map fun i => (a i).hit k) = 0) := by
  induction l generalizing x p d with
  | nil =>
    rw [show used a []=0 from rfl,sub_zero]
    exact ⟨homogeneous P h c,fun n => (not_lt_of_ge e n).elim⟩
  | cons i l ih =>
    rw [show used a (i::l) = (a i).periods + used a l by simp [used],
      ← sub_sub,List.map_cons]
    by_cases t : (a i).periods ≤ d
    · have r := ih (Hom.hit P h (a i)) (decrement (a i) c) (sub_nonneg.mpr t)
      exact ⟨r.1,fun f => r.2 (by omega)⟩
    have r : a i = .ordinary ∧ d = 0 := by
      cases l' : a i <;> rw [l',Label.periods] at t <;> simp <;> omega
    obtain ⟨a0,rfl⟩ := r
    rw [a0,Label.hit, Laurent.incoming,List.foldl_cons,Hit.act,pow_one,
      (homogeneous P h c).constant]
    have z := incoming_zero P (l.map (fun i => (a i).hit k))
    rw [Laurent.incoming] at z
    rw [z]
    exact ⟨by simp [Level],fun _ => rfl⟩

def budget (js : Fin (b+1) → Key I) (w : Fin m → E P) : Vertex b m → ℤ :=
  Sum.elim (fun i => (js i).r + Weight.eta (js i).s) (fun i => (w i).2)

variable (o : Weight.Labels I) {js : Fin (b+1) → Key I} {w : Fin m → E P}
variable [LinearOrder K] (μ : Measure K k b m) (G : Decorated P b m)

theorem budget_level (j : Vertex b m) :
    (Sum.elim (aero ∘ js) (coord ∘ w) j).1 -
      (Sum.elim (aero ∘ js) (coord ∘ w) j).2 = 2 * budget js w j := by
  cases j with
  | inl i => simp only [budget,aero,Sum.elim_inl,Function.comp_apply];omega
  | inr i => exact gap P (w i)

theorem budget_nonneg (i : Vertex b m) (h : ∀ a,0 ≤ (js a).r)
    (s : ∀ a,0 ≤ (w a).2) : 0 ≤ budget js w i := by
  cases i with
  | inl a =>
    have t := h a
    simp only [budget,Sum.elim_inl,Weight.eta]
    split <;> omega
  | inr a => exact s a

/-- The budget includes the factor u supplied by an Euler slot, at the
aerial vertex, before any incoming differentiation. -/
theorem packet_bound (h : ∀ a,0 ≤ (js a).r) (s : ∀ a,0 ≤ (w a).2)
    (v : Vertex b m → P.S)
    (nz : (G.packet μ).apply P v (sample o js w) ≠ 0) (i : Vertex b m) :
    used G.label (G.incomingOrder i) ≤ budget js w i ∧
      Level P (budget js w i - used G.label (G.incomingOrder i))
        (Laurent.incoming P (sample o js w i) (G.flags i)) := by
  have d := hit_data P G.label (G.incomingOrder i) (sample_hom o js w i)
    (budget_level i) (budget_nonneg i h s)
  refine ⟨?_, d.1⟩
  by_contra! t
  apply nz
  change (μ.weight G.toGraph * G.prefactor v) • Laurent.wedge P G.flags G.order (sample o js w) = 0
  have hi : i ∈ G.order := List.mem_toFinset.mp (by rw [G.complete];exact Finset.mem_univ _)
  have z : Laurent.wedge P G.flags G.order (sample o js w) = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨i,hi,d.2 t⟩)
  rw [z,smul_zero]

#print axioms decrement
#print axioms hit_data
#print axioms budget_level
#print axioms packet_bound
end Ordinary
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
