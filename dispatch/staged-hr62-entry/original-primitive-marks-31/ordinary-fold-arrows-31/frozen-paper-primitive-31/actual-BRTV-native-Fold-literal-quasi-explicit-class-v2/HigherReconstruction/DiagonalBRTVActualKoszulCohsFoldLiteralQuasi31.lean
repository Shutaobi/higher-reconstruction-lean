import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralInverseHomotopies31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Quasi maps of the actual strict bounded projective K source become
invertible in the original literal H⁰. Both witnesses retain the
same strict literal Fold representative, not an arbitrary choice in H⁰. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
open DiagonalClasses (cls_eq)
open DiagonalEnriched (boundary_at)
universe u v w
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

private theorem foldOriginalClass_of_identity_sub_boundary31 {S : Type w}
    (L : Table.{u,v,w} k S) (U : S) (z : L.ZMap U U 0)
    (w : (L.hom U U).X (-1)) (hw : (L.hom U U).d (-1) w = L.id U-z.val) :
    Table.degreeZero z = L.ident U := by
  let e : L.ZMap U U 0 := ⟨L.id U,L.closed U⟩
  have hb := (boundary_at (D:=L.hom U U) (n:=(-1:ℤ)) (e.val-z.val)).mpr ⟨w,hw⟩
  exact ((cls_eq e z).mpr hb).symm

theorem actualCohsFoldLiteral_quasiInvertible31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (f : A.val ⟶ B.val) (hf : quasi31 F f) :
    (Z2.literal (algebraMap k (P k I)) F).dg.Invertible
      (Table.degreeZero (actualCohsFoldLiteralStrictCycle31 f)) := by
  obtain ⟨Q⟩ := foldActualNativeQuasi_gradedWitness31 f A.property B.property hf
  let L := (Z2.literal (algebraMap k (P k I)) F).dg
  let g := actualCohsFoldLiteralInverseCycle31 Q
  let h := actualCohsFoldLiteralStrictCycle31 f
  let e := zero_add (0 : ℤ)
  refine ⟨Table.degreeZero g, ?_,?_⟩
  · exact (L.comp_cls e g h).trans (foldOriginalClass_of_identity_sub_boundary31 L
      (actualCohsFoldLabel31 A) (L.zcomp e g h) (actualCohsFoldLiteralOdd31 A Q.a)
        (actualCohsFoldLiteral_inverseRight31 Q))
  · exact (L.comp_cls e h g).trans (foldOriginalClass_of_identity_sub_boundary31 L
      (actualCohsFoldLabel31 B) (L.zcomp e h g) (actualCohsFoldLiteralOdd31 B Q.b)
        (actualCohsFoldLiteral_inverseLeft31 Q))

theorem actualCohsFoldLiteral_quasiClassIsIso31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (f : A.val ⟶ B.val) (hf : quasi31 F f) :
    IsIso (show
      (⟨actualCohsFoldLabel31 A⟩ : Table.OriginalHZeroObj31 (Z2.literal (algebraMap k (P k I)) F).dg) ⟶
        ⟨actualCohsFoldLabel31 B⟩ from Table.degreeZero (actualCohsFoldLiteralStrictCycle31 f)) := by
  let L := (Z2.literal (algebraMap k (P k I)) F).dg
  let U := actualCohsFoldLabel31 A
  let V := actualCohsFoldLabel31 B
  let z : L.Hom U V 0 := Table.degreeZero (actualCohsFoldLiteralStrictCycle31 f)
  change IsIso (show (⟨U⟩ : Table.OriginalHZeroObj31 L) ⟶ ⟨V⟩ from z)
  have h : L.Invertible z := actualCohsFoldLiteral_quasiInvertible31 f hf
  obtain ⟨v,h₁,h₂⟩ := h
  exact ⟨⟨(show (⟨V⟩ : Table.OriginalHZeroObj31 L) ⟶ ⟨U⟩ from v),h₁,h₂⟩⟩

theorem actualCohsFoldLiteral_quasiIsIso31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (f : A.val ⟶ B.val) (hf : quasi31 F f) :
    IsIso ((actualCohsFoldLiteralHZeroFunctor31 F).map
      (show (⟨A⟩ : Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F)) ⟶ ⟨B⟩ from
        Table.degreeZero (actualCohsFoldSourceStrictCycle31 f))) := by
  unfold actualCohsFoldLiteralHZeroFunctor31
  rw [Table.closedHZeroReadbackFunctor31_class]
  change IsIso (show
    (⟨actualCohsFoldLabel31 A⟩ : Table.OriginalHZeroObj31 (Z2.literal (algebraMap k (P k I)) F).dg) ⟶
      ⟨actualCohsFoldLabel31 B⟩ from Table.degreeZero (actualCohsFoldLiteralStrictCycle31 f))
  exact actualCohsFoldLiteral_quasiClassIsIso31 f hf

#print axioms actualCohsFoldLiteral_quasiInvertible31
#print axioms actualCohsFoldLiteral_quasiClassIsIso31
#print axioms actualCohsFoldLiteral_quasiIsIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
