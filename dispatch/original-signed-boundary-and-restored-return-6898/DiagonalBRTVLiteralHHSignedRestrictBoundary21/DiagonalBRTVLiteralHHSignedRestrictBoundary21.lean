import HigherReconstruction.DiagonalWalkDegree

/-! Restrict the actual signed degree-minus-one primitive on a full dg
embedding. This is before choosing a Hochschild model, and does not use
invertibility of either restriction of a Keller graph. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower
universe u v w a
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T} {A : L.Embedding M}

theorem restrict_signed_boundary21 (q : Total A) (c e : Walk.Cycle M 0)
    (h : TermsAt M (-1))
    (hh : ∀ {x y : T} {n : ℤ} (v : Walk M x y) (p : v.deg + (-1) = n),
      c.terms v (n:=n+1) (by omega) - e.terms v (n:=n+1) (by omega) =
        (M.hom x y).d n (h v p) - rhs h v (congrArg (·+1) p))
    {x y : S} {n : ℤ} (v : Walk L x y) (p : v.deg + (-1) = n) :
    (Cycle.restrict q c).terms v (n:=n+1) (by omega) -
        (Cycle.restrict q e).terms v (n:=n+1) (by omega) =
      (L.hom x y).d n (pull q h v p) - rhs (pull q h) v (congrArg (·+1) p) := by
  have hc := Cycle.restrict_eq q c (n:=n+1) v (by omega)
  have he := Cycle.restrict_eq q e (n:=n+1) v (by omega)
  have hf : Fits A (pull q h) h := pull_fits q h
  apply (q x y (n+1)).injective
  simp only [map_sub]
  rw [hc, he, deriv_map, hf v p, Fits.map_rhs hf v (congrArg (·+1) p)]
  exact hh (v.map A) (by rw [deg_map,p])

theorem cohomologous_restrict21 (q : Total A) {c e : Walk.Cycle M 0}
    (related : Cohomologous c e) : Cohomologous (Cycle.restrict q c) (Cycle.restrict q e) := by
  obtain ⟨h,lin,eq⟩ := related
  refine ⟨pull q h, Fits.linear (pull_fits q h) q lin, ?_⟩
  intro x y n v p
  exact restrict_signed_boundary21 q c e h eq v p

#print axioms restrict_signed_boundary21
#print axioms cohomologous_restrict21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
