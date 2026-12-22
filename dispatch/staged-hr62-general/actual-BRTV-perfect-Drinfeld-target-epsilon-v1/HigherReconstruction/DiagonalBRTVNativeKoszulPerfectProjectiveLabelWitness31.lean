import HigherReconstruction.DiagonalBRTVNativeKoszulActualFoldPerfectEpsilon31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveOntoCover31

/-! Every exact bounded representative of an original R-perfect
object supplies an eligible strict projective marker, using the
true finite projective quasi cover in the same K category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

theorem nativeKoszulDerived_projectedObj31 (B : BoundedCoh R) :
    (nativeKoszulDerived31 s).obj ((qAc R).obj B) = (q31 F).obj (nativeKoszulObj31 s B) :=
  rfl

variable [Fintype I]

theorem nativeKoszulPerfectProjectiveLabel_witness31 (a : Affine F) (B : BoundedCoh R)
    (hB : nativePerfectK31 R B) :
    ∃ A : actualKoszulFiniteProjectiveObj31 F,
      ∃ p : A.val ⟶ nativeKoszulObj31 s B, quasi31 F p ∧ nativeKoszulPerfectProjectiveLabel31 s A := by
  obtain ⟨A,p,hp,_⟩ := actualKoszulCohsProjectiveOntoCover31 a (nativeKoszulObj31 s B)
  letI : IsIso ((q31 F).map p) := q31_inverts p hp
  let e : (nativeKoszulDerived31 s).obj ((qAc R).obj B) ≅ (q31 F).obj A.val :=
    eqToIso (nativeKoszulDerived_projectedObj31 s B) ≪≫ (asIso ((q31 F).map p)).symm
  exact ⟨A,p,hp,⟨(qAc R).obj B,hB,⟨e⟩⟩⟩

#print axioms nativeKoszulDerived_projectedObj31
#print axioms nativeKoszulPerfectProjectiveLabel_witness31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
