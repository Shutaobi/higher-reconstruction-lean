import HigherReconstruction.DiagonalBRTVActualKoszulCohsAcyclicLabels31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectivePre31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsConeAcyclic31

/-! The actual represented native cone can be given an acyclic
object label for any original closed arrow between acyclic labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k]

variable {F : P k I}

def actualKoszulCohsAcyclicConeLabel31 (A B : ActualKoszulCohsAcyclicObj31 F)
    (f : A.val ⟶ B.val) : ActualKoszulCohsAcyclicObj31 F :=
  ⟨actualKoszulCohsProjectiveCone31 f,
    actualKoszulCohsProjectiveCone_acyclicEndpoints31 f A.property B.property⟩

theorem actualKoszulCohsAcyclicConeLabel_has31 (A B : ActualKoszulCohsAcyclicObj31 F)
    (x : (actualKoszulFiniteProjectiveCohsTable31 F).ZMap A.val B.val 0) :
    ∃ (C : ActualKoszulCohsAcyclicObj31 F)
      (c : (actualKoszulFiniteProjectiveCohsTable31 F).Test A.val B.val C.val),
        c.f = x ∧ c.represents := by
  obtain ⟨f,hf⟩ := actualKoszulCohsHZero_strictCycleSurj31 (A:=A.val) (B:=B.val) x
  refine ⟨actualKoszulCohsAcyclicConeLabel31 A B f,actualKoszulCohsProjectiveConeTest31 f,?_,?_⟩
  · exact (actualKoszulCohsProjectiveConeTest_f31 f).trans hf
  · exact actualKoszulCohsProjectiveConeRepresents31 f

#print axioms actualKoszulCohsAcyclicConeLabel31
#print axioms actualKoszulCohsAcyclicConeLabel_has31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
