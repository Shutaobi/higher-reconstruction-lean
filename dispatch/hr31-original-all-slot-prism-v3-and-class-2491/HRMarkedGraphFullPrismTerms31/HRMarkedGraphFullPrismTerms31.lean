import HigherReconstruction.HRMarkedGraphPrismWholeMultilinear31

/-! Descend the already computed seam insertion using the actual strict
degreewise inverse of a full inclusion. The underlying prism is not
changed, rescaled or extended by an arbitrary Hochschild lift. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y : S} {r n : ℤ}

def auditFullPrismTerms31 (q : Total F) (f : TermsAt (glue F) r) : TermsAt L (r-1) :=
  fun {x y n} w _ => (LinearEquiv.ofBijective (F.push x y n) (q x y n)).symm
    (auditSeamPrism F f w n)

theorem auditFullPrismTerms_push31 (q : Total F) (f : TermsAt (glue F) r)
    (w : Walk L x y) (hw : w.deg+(r-1)=n) :
    F.push x y n (auditFullPrismTerms31 F q f w hw) = auditSeamPrism F f w n :=
  (LinearEquiv.ofBijective (F.push x y n) (q x y n)).apply_symm_apply _

theorem auditFullPrismTerms_linear31 (q : Total F) (f : TermsAt (glue F) r) (hf : Multilinear f) :
    Multilinear (auditFullPrismTerms31 F q f) := by
  intro X Y Z D p n v u h
  obtain ⟨g,hg⟩ := audit_seam_prism_all_slot_linear31 F f hf v u h
  let E := LinearEquiv.ofBijective (F.push X Z n) (q X Z n)
  refine ⟨E.symm.toLinearMap.comp g,fun a => ?_⟩
  change E.symm (auditSeamPrism F f (v.append (.cons a u)) n) = E.symm (g a)
  rw [hg]

#print axioms auditFullPrismTerms_push31
#print axioms auditFullPrismTerms_linear31
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
