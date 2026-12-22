import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawPerfectCone31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectShift31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulTablePretriangulated31
import HigherReconstruction.DiagonalBRTVTableFullPreLabelWitness31

/-! Full actual K-perfect subtable at the same shift and cone labels.
These are exactly the hypotheses of the literal Drinfeld application,
not a property of an arbitrary equivalent enhancement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
open TableHomLift31 (liftTable liftTable_pretriangulated31)
variable [Fintype I]
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))

include Q₁ a h₁ in
theorem nativeAllKoszulPerfectFullPretriangulated31 (hMap : NativeBoundedProjectiveQAcHomOnto31 R) :
    ((actualKoszulCohsTable31 F).full (fun A : Subtype (nativeAllKoszulPerfectLabel31 s) => A.val)).Pretriangulated := by
  apply Table.fullPretriangulated_of_labelWitness31
  · intro A n
    exact ⟨⟨A.val.nativeKoszulShift31 n,nativeAllKoszulPerfectLabel_shift31 s n A.property⟩,
      (nativeAllKoszulShiftMatrix31 A.val n).hasShift⟩
  · intro A B f
    obtain ⟨g,hg⟩ := nativeAllKoszulSourceStrictCycle_surj31 (A:=A.val) (B:=B.val) f
    exact ⟨⟨nativeKoszulCone31 g,nativeAllKoszulPerfectLabel_cone31 s Q₁ a h₁ hMap g A.property B.property⟩,
      nativeAllKoszulConeTest31 g,(nativeAllKoszulConeTest_f31 g).trans hg,nativeAllKoszulConeRepresents31 g⟩

include Q₁ a h₁ in
theorem nativeAllKoszulPerfectLiftFullPretriangulated31 (hMap : NativeBoundedProjectiveQAcHomOnto31 R) :
    ((liftTable (actualKoszulCohsTable31 F)).full
      (fun A : Subtype (nativeAllKoszulPerfectLabel31 s) => A.val)).Pretriangulated :=
  liftTable_pretriangulated31 (nativeAllKoszulPerfectFullPretriangulated31 s Q₁ a h₁ hMap)

#print axioms nativeAllKoszulPerfectFullPretriangulated31
#print axioms nativeAllKoszulPerfectLiftFullPretriangulated31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
