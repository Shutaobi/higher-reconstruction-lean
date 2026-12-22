import HigherReconstruction.DiagonalBRTVActualKoszulCohsAcyclicNativeClasses31
import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31

/-! For the exact Match produced by actual represented-cone uniqueness,
lower the two original classes through the literal universe lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable liftHZeroEquiv31 liftHZeroEquiv31_comp liftHGrade_ident31)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : actualKoszulFiniteProjectiveObj31 F}

theorem actualKoszulCohs_acyclic_of_liftedMatch31
    (m : (liftTable (actualKoszulFiniteProjectiveCohsTable31 F)).Match A B)
    (hB : Acyclic B.val.base.cochain) : Acyclic A.val.base.cochain := by
  let L := actualKoszulFiniteProjectiveCohsTable31 F
  let f := (liftHZeroEquiv31 L A B).symm (Table.degreeZero m.f)
  let g := (liftHZeroEquiv31 L B A).symm (Table.degreeZero m.g)
  have hf : liftHZeroEquiv31 L A B f = Table.degreeZero m.f :=
    (liftHZeroEquiv31 L A B).apply_symm_apply _
  have hg : liftHZeroEquiv31 L B A g = Table.degreeZero m.g :=
    (liftHZeroEquiv31 L B A).apply_symm_apply _
  have hm : L.comp (zero_add (0:ℤ)) g f = L.ident A := by
    apply (liftHZeroEquiv31 L A A).injective
    rw [liftHZeroEquiv31_comp,hf,hg,m.gf]
    exact (liftHGrade_ident31 L A).symm
  exact actualKoszulCohs_acyclic_of_nativeClassRetraction31 f g hm hB

#print axioms actualKoszulCohs_acyclic_of_liftedMatch31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
