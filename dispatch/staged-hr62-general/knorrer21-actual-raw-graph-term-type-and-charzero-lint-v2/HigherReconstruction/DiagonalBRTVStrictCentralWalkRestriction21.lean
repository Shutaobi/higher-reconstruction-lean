import HigherReconstruction.DiagonalWalkCycle

/-! Restriction of the strict central cocycle is determined on every
typed word by the raw zero-slot compatibility, not by its H⁰ action. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.Cycle
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}

private theorem strictCycle_eq_of_terms21 {a b : Cycle L 0}
    (h : @Eq (TermsAt L 0) (@a.terms) (@b.terms)) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem restrict_fromCenter_of_raw21 (F : L.Embedding M) (q : Total F)
    (l : L.Strict) (r : M.Strict)
    (hscalar : ∀ x, F.push x x 0 (l.z x).val = (r.z (F.obj x)).val) :
    restrict q (fromCenter r) = fromCenter l := by
  apply strictCycle_eq_of_terms21
  funext x y n v h
  apply (q x y n).injective
  rw [(restrict_eq q (fromCenter r)) v h]
  cases v with
  | nil =>
    have e : n = 0 := by simpa only [deg_nil,add_zero] using h.symm
    subst n
    exact (hscalar _).symm
  | cons a v =>
    change 0 = F.push _ _ _ 0
    exact (map_zero _).symm

#print axioms restrict_fromCenter_of_raw21
end HigherReconstruction.PointRecovery.Morita.Table.Walk.Cycle
end
