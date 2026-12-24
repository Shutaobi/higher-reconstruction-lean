import HigherReconstruction.PaperJoins.Sec031OriginalDREquivalenceOnActualPiZeroWithoutGlobalInverse
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {P : Palette k I} {W : ℕ} {o : Weight.Labels I}

/-- Components of the original full Clifford simplicial MC problem. -/
def originalSideArrayComponentSetoid31 (P:Palette k I) (j:Side) (M:ℤ) : Setoid (Vert P j M) where
  r:=(arrays P j M).Linked
  iseqv:=⟨fun _=>.refl _,fun h=>.symm _ _ h,fun h g=>.trans _ _ _ h g⟩

/-- The image of an arbitrary fixed vertex lift with the same even mark induces
a genuine bijection on original full odd pi-zero. It is surjective, not only
injective on pairs of selected cubic vertices. The only inverse used below is
the inverse of a bijection of quotient sets, never an inverse of cochains. -/
theorem genuineDRMarkedFixedLiftHasBijectiveFullOddComponents31
    (dr:ActualDRPiZero31 k I) (T:Series P W) (g:T.DG o) (q:Cut.TailQuasi P W T.first)
    (B:Left o W k→Vert P .fixed (W:ℤ)) (mark:∀x,HigherReconstruction.OddRoof.Taylor.restrict P (B x).val=T.star x.val) :
    ∃ E:Quotient (sourceEq o W k) ≃ Quotient (originalSideArrayComponentSetoid31 P .odd (W:ℤ)),
      ∀ x, E (Quotient.mk _ x)=Quotient.mk _ (straight (inclusion_DR P (W:ℤ)) (B x)) := by
  classical
  let M:ℤ:=W
  let r:=literal_DR P M
  let i:=inclusion_DR P M
  obtain ⟨wR⟩:=dr (InstanceOf.linear P .fixed .even M _ r (fun m _=>strict_quasi (r.linear m)))
  obtain ⟨wI⟩:=dr (InstanceOf.linear P .fixed .odd M _ i (fun m _=>strict_quasi (i.linear m)))
  obtain ⟨eR,hR⟩:=wR.classes31 (originalSideArrayComponentSetoid31 P .fixed M) (targetEq P W)
    (fun _ _=>Iff.rfl) target_iff
  obtain ⟨eI,hI⟩:=wI.classes31 (originalSideArrayComponentSetoid31 P .fixed M)
    (originalSideArrayComponentSetoid31 P .odd M) (fun _ _=>Iff.rfl) (fun _ _=>Iff.rfl)
  obtain ⟨e0,h0⟩:=T.star_classes ((consumeActualDRPiZero31 dr).2 P o W) g q
  refine ⟨(e0.trans eR.symm).trans eI,?_⟩
  intro x
  have v:straight r (B x)=T.starRight g x:=Subtype.ext (mark x)
  have h : eR (Quotient.mk _ (B x))=e0 (Quotient.mk _ x) := by
    rw [hR,v,h0]
  change eI (eR.symm (e0 (Quotient.mk _ x)))=_
  rw [←h,Equiv.symm_apply_apply]
  exact hI (B x)

#print axioms genuineDRMarkedFixedLiftHasBijectiveFullOddComponents31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial
end
