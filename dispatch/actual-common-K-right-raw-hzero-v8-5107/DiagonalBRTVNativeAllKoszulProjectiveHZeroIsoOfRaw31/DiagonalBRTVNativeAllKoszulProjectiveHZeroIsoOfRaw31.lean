import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictToHZero31

/-! The actual projective raw strict-to-H⁰ functor is full on
its literal same labels. Thus precomposition with it detects
the precise ordinary natural comparison, not just equality on
selected closed morphisms. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalClasses (cls exacts)
universe u w
variable {k I : Type u} [Field k] {F : P k I}
variable {D : Type w} [_root_.CategoryTheory.Category D]
set_option maxRecDepth 4700

theorem nativeAllKoszulProjectiveHZeroStrictRep31
    {A B : actualKoszulFiniteProjectiveObj31 F} (m : (actualKoszulFiniteProjectiveCohsTable31 F).Hom A B 0) :
    ∃ f : A ⟶ B, (actualKoszulCohsStrictToHZero31 F).map f = m := by
  obtain ⟨z,rfl⟩ := (exacts ((actualKoszulFiniteProjectiveCohsTable31 F).hom A B) 0).mkQ_surjective m
  have hz : ((actualCohsKLinearComplex31 A.val B.val).d 0 z.val).val = 0 :=
    congrArg Subtype.val (show ((actualKoszulFiniteProjectiveCohsTable31 F).hom A B).d 0 z.val = 0 from z.property)
  rw [actualCohsKLinear_d_read31] at hz
  let q : actualKoszulCohsClosedZero31 A.val B.val := ⟨z.val,hz⟩
  let E := actualKoszulCohsClosedZeroEquiv31 A.val B.val
  let f : A.val ⟶ B.val := E.symm q
  refine ⟨(show A ⟶ B from f),?_⟩
  change cls ((actualKoszulFiniteProjectiveCohsTable31 F).hom A B) 0 (actualCohsFoldSourceStrictCycle31 f) =
    cls ((actualKoszulFiniteProjectiveCohsTable31 F).hom A B) 0 z
  exact congrArg (cls ((actualKoszulFiniteProjectiveCohsTable31 F).hom A B) 0) (Subtype.ext (congrArg Subtype.val (E.apply_symm_apply q)))

def nativeAllKoszulProjectiveHZeroIsoOfRaw31
    (G H : Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F) ⥤ D)
    (e : actualKoszulCohsStrictToHZero31 F ⋙ G ≅ actualKoszulCohsStrictToHZero31 F ⋙ H) :
    G ≅ H :=
  NatIso.ofComponents (fun A => e.app A.val) (by
    intro A B f
    cases A with
    | mk A =>
      cases B with
      | mk B =>
        obtain ⟨g,rfl⟩ := nativeAllKoszulProjectiveHZeroStrictRep31 (k:=k) (I:=I) (F:=F)
          (A:=A) (B:=B) f
        exact e.hom.naturality g)

#print axioms nativeAllKoszulProjectiveHZeroStrictRep31
#print axioms nativeAllKoszulProjectiveHZeroIsoOfRaw31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
