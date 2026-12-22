import HigherReconstruction.DiagonalGraphWalkForm31

/-! The zero-direction case of the very same graph word cannot
contribute to a multilinear coefficient. The zero is that of
graph Hom, not a substituted new zero word. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
universe u v w a
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
variable (F : L.Embedding M)

theorem forbiddenWalk_coeff_zero31 {x y : S ⊕ T} {s : S} {t : T} {p r n : ℤ}
    (f : TermsAt (glue F) r) (hf : Multilinear f)
    (P : Table.Walk (glue F) (.inr t) y)
    (c : ((glue F).hom (.inl s) (.inr t)).X p)
    (U : Table.Walk (glue F) x (.inl s))
    (h : (P.append (Table.Walk.cons (p:=p) c U)).deg+r=n) :
    f (P.append (Table.Walk.cons (p:=p) c U)) h = 0 := by
  have hg : P.deg+(p-1+U.deg)+r=n := by
    simpa only [deg_append,deg_cons] using h
  obtain ⟨e,he⟩ := hf (p:=p) (n:=n) P U hg
  have hc : c=0 := void_zero F c
  change Slot f P U hg c = 0
  exact (he c).trans ((congrArg e hc).trans (map_zero e))

#print axioms forbiddenWalk_coeff_zero31
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
