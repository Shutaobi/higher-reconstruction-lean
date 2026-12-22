import HigherReconstruction.DiagonalWalkCoeffs

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} {F : L.Embedding M}
  {r n : ℤ} {x y : S}

/-- Linear combinations of the original signed word functions. -/
def auditTermMix {S₀ : Type w} {L₀ : Table.{u,v,w} k S₀}
    (a b : k) (f g : TermsAt L₀ r) : TermsAt L₀ r :=
  fun u h => a • f u h + b • g u h

theorem audit_walk_pull_add (Q : Total F) (f g : TermsAt M r)
    (u : Walk L x y) (h : u.deg+r=n) :
    pull Q (fun w e => f w e + g w e) u h = pull Q f u h + pull Q g u h := by
  simp only [pull,map_add]

theorem audit_walk_pull_smul (Q : Total F) (a : k) (f : TermsAt M r)
    (u : Walk L x y) (h : u.deg+r=n) :
    pull Q (fun w e => a • f w e) u h = a • pull Q f u h := by
  simp only [pull,map_smul]

/-- On each actual walk this is the inverse of the same linear map on
the same Hom space. In particular it combines the raw homotopy witnesses,
not just their boundary classes. -/
theorem audit_pull_term_mix (Q : Total F) (a b : k) (f g : TermsAt M r)
    (u : Walk L x y) (h : u.deg+r=n) :
    pull Q (auditTermMix a b f g) u h = auditTermMix a b (pull Q f) (pull Q g) u h := by
  simp only [pull,auditTermMix,map_add,map_smul]

#print axioms audit_walk_pull_add
#print axioms audit_walk_pull_smul
#print axioms audit_pull_term_mix
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
