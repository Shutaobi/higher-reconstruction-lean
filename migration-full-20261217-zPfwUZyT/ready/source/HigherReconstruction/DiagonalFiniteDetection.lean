import HigherReconstruction.DiagonalFiniteYoneda

/-!
# A generated probe detects acyclicity by a genuine retract on cohomology

One lifts just the identity class, not an inverse chain isomorphism.
The resulting boundary is carried into a boundary by every cycle.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
open DiagonalCurved FormalDiagonalHessian DiagonalAction
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {n q t : ℤ}
namespace FiniteProbe
variable {I : Type} (B : I → Probe A p)

variable (i : I) {P : ModuleR (family B)}

theorem retract_id (r : Natural P (obj B i)) (hr : Quasi (r.atObj i)) :
    ∃ a : (maps (obj B i) P).X 0, (maps (obj B i) P).d 0 a = 0 ∧
      one (obj B i) - times (zero_add 0) (closedMap r) a ∈
        boundaries (maps (obj B i) (obj B i)) 0 := by
  obtain ⟨x,hx,h⟩ := boundary_lift _ hr ((family B).unit i) (closed_identity B i)
  have ha : (maps (obj B i) P).d 0 (sectionAt B i P 0 x) = 0 := by
    rw [section_d,hx,map_zero]
  refine ⟨sectionAt B i P 0 x,ha,boundary_detect _ (ev_quasi B i (obj B i)) _ ?_ ?_⟩
  · rw [map_sub,one,closed_d,times_closed _ (closed_d r) ha,sub_zero]
  · rw [map_sub]
    have e : (atIdentity B i (obj B i)).app 0
        (times (zero_add 0) (closedMap r) (sectionAt B i P 0 x)) = (r.atObj i).app 0 x := by
      change (times (zero_add 0) (closedMap r) (sectionAt B i P 0 x)).val i 0 0 ⟨add_zero _⟩ ((family B).unit i) = _
      rw [times_at _ _ _ _ _ (add_zero 0)]
      exact congrArg ((r.atObj i).app 0) (P.unital i 0 x)
    rw [e]
    exact h

theorem detect_acyclic (j : I) (g : Presented (Q:=family B) j (obj B i))
    (C : ModuleR (family B)) (h : Acyclic (C.c j)) : Acyclic (C.c i) := by
  obtain ⟨P,hP,r,hr⟩ := g
  obtain ⟨a,ha,he⟩ := retract_id B i r (hr i)
  refine Acyclic.of_quasi ?_ _ (ev_quasi B i C)
  intro n z hz
  have hm := (boundary_at _).mpr (hP C h n ((before r C).app (n+1) z)
    (by rw [(before r C).comm,hz,map_zero]))
  rw [before_eq] at hm
  have h₁ := times_boundary (add_zero (n+1)) hz he
  have h₂ := boundary_times (add_zero (n+1)) hm ha
  rw [times_sub,times_one] at h₁
  rw [times_assoc _ _ (zero_add 0) (add_zero (n+1))] at h₂
  have e := (boundaries _ _).add_mem h₁ h₂
  rw [sub_add_cancel] at e
  exact (boundary_at z).mp e

#print axioms retract_id
#print axioms detect_acyclic
end FiniteProbe
end
end HigherReconstruction.DiagonalEnriched
