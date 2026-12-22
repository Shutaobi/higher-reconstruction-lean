import HigherReconstruction.DiagonalWalkDegree

/-! # Integer-degree categorical Hochschild restriction
The literal cochain proof uses arbitrary composable homogeneous words.
The shifted degree p has cochain degree p+1, so its boundaries have
cochain degree (p−1)+1. No Hochschild restriction equivalence is assumed. -/
noncomputable section

namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe u v w a
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T} {F : L.Embedding M}

set_option maxHeartbeats 450000
set_option maxRecDepth 5000

/-- Literal equality modulo a signed coboundary in shifted degree p.  The
witness is evaluated on every word, not just diagonal or nonempty words. -/
def CohomologousAt {p : ℤ} (c e : Cycle L (p+1)) : Prop :=
  ∃ b : TermsAt L (p-1+1), Multilinear b ∧
    ∀ {x y : S} {n : ℤ} (w : Walk L x y) (wd : w.deg + (p-1+1) = n),
      c.terms w (n:=n+1) (by omega) - e.terms w (n:=n+1) (by omega) =
      (L.hom x y).d n (b w wd) - rhs b w (congrArg (·+1) wd)

theorem CohomologousAt.zero_iff (c e : Cycle L 0) :
    CohomologousAt (p:=-1) c e ↔ Cohomologous c e := Iff.rfl

theorem CohomologousAt.restrict {p : ℤ} {c e : Cycle M (p+1)}
    (q : Total F) (h : CohomologousAt c e) :
    CohomologousAt (Cycle.restrict q c) (Cycle.restrict q e) := by
  obtain ⟨b, hb, eq⟩ := h
  have fit : Fits F (pull q b) b := pull_fits q b
  refine ⟨pull q b, fit.linear q hb, ?_⟩
  intro x y n w wd
  have wdc : w.deg + (p+1) = n+1 := by omega
  have wdb : w.deg + (p-1+1) + 1 = n+1 := congrArg (·+1) wd
  have mapped : (w.map F).deg + (p-1+1) = n := by
    rw [deg_map]
    exact wd
  apply (q x y (n+1)).injective
  calc
    F.push x y (n+1)
        ((Cycle.restrict q c).terms w wdc - (Cycle.restrict q e).terms w wdc) =
        c.terms (w.map F) (n:=n+1) (by omega) -
          e.terms (w.map F) (n:=n+1) (by omega) := by
      rw [map_sub, Cycle.restrict_eq q c w wdc, Cycle.restrict_eq q e w wdc]
    _ = (M.hom (F.obj x) (F.obj y)).d n (b (w.map F) mapped) -
        rhs b (w.map F) (congrArg (·+1) mapped) :=
      eq (w.map F) mapped
    _ = F.push x y (n+1)
        ((L.hom x y).d n (pull q b w wd) -
          rhs (pull q b) w wdb) := by
      rw [map_sub, deriv_map, fit w wd, fit.map_rhs w wdb]

#print axioms CohomologousAt.zero_iff
#print axioms CohomologousAt.restrict
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
