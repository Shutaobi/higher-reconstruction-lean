import HigherReconstruction.HRMarkedGraphFullPrismSignedBoundary21
import HigherReconstruction.DiagonalWalkActualHRestriction31

/-! Take the actual class of the original prism, in each cochain
degree. In odd degree the same witness certifies the reversed
difference, so no new cochain choice or abstract comparison is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk PointRecovery.Morita.Hoch DiagonalWeights DiagonalClasses
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,s} k T} (F : L.Embedding M)

theorem auditFullPrism_actualWalkClass21 (q : Total F) {r : ℤ}
    (c : Walk.Cycle (glue F) r) :
    actualWalkClass31 (Cycle.restrict (left_total F) c) =
      actualWalkClass31 (Cycle.restrict q (Cycle.restrict (right_total F) c)) := by
  obtain ⟨p,rfl⟩ : ∃ p : ℤ, r=p+1 := ⟨r-1,by omega⟩
  let l := Cycle.restrict (left_total F) c
  let z := Cycle.restrict q (Cycle.restrict (right_total F) c)
  have hb (j : ℤ) (hj : p+1-1=j) :
      ∃ t : TermsAt L j, Multilinear t ∧
        ∀ {X Y : S} {n : ℤ} (w : Walk L X Y) (hw : w.deg+j=n),
          (L.hom X Y).d n (t w hw) - rhs t w (congrArg (·+1) hw) =
          twist (p+1) (l.terms w (n:=n+1) (by omega) - z.terms w (n:=n+1) (by omega)) := by
    subst j
    exact ⟨auditFullPrismTerms31 F q c.terms,
      auditFullPrismTerms_linear31 F q c.terms c.linear,
      fun {_ _ _} w hw => auditFullPrism_restrictedBoundary21 F q c w hw⟩
  obtain ⟨t,ht,h⟩ := hb p (by omega)
  change actualWalkClass31 l = actualWalkClass31 z
  by_cases hp : (p+1)%2=0
  · apply (actualWalkClass31_eq_iff (r:=p) l z).mpr
    refine ⟨t,ht,?_⟩
    intro X Y n w hw
    simpa only [twist,if_pos hp] using (h w hw).symm
  · symm
    apply (actualWalkClass31_eq_iff (r:=p) z l).mpr
    refine ⟨t,ht,?_⟩
    intro X Y n w hw
    simpa only [twist,if_neg hp,neg_sub] using (h w hw).symm

theorem auditFullPrism_actualWalkPullH21 (q : Total F) (r : ℤ)
    (x : H (actualWalkHochschild31 (glue F)) r) :
    actualWalkPullH31 (left_total F) r x =
      actualWalkPullH31 q r (actualWalkPullH31 (right_total F) r x) := by
  obtain ⟨c,rfl⟩ := actualWalkClass31_surjective x
  rw [actualWalkPullH31_literal (left_total F) c,
    actualWalkPullH31_literal (right_total F) c,
    actualWalkPullH31_literal q (Cycle.restrict (right_total F) c)]
  exact auditFullPrism_actualWalkClass21 F q c

#print axioms auditFullPrism_actualWalkClass21
#print axioms auditFullPrism_actualWalkPullH21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
