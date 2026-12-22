import HigherReconstruction.DiagonalBRTVOriginalCompletedJetModuleComparison21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralCohomJetModule21

/-! For the fixed recorded Z, replacing completed scalar extension by
ordinary scalar extension of its native cohomology uses exactly the
jet action supplied on Z. The q_R carry selects the input and is not
asserted to be scalar-linear over either completed coefficient ring. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open ContactFormal ContactDescent.Disk SYStalk.OmegaCup31
open scoped TensorProduct
universe u v
variable {k I R : Type u} (K : Type v) [Field k] [Field K] [Algebra k K]
  [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R] {F : P k I} {b : I → P k I}
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R)

theorem actualTransportedRightLiteralCohomJetBaseChange21
    (s : Fibre k R F) (p : ConstructedProjectiveQuartetInputs31 s)
    (a : Affine F) (hF : F ≠ 0) (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (hb : Splits F b) (order : LiteralStandardTakahashiPublished21 k s)
    (qR : Route ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)) (T₀).supported)
    (Y : (T₀).supported.Obj)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (hZ : qR.carries Z Y) :
    letI : Algebra (P k I) (P K I) := Z2.originalCompletedCoefficientAlgebra21 k K I
    letI : IsScalarTower k (P k I) (P K I) := Z2.originalCompletedCoefficientTower21 k K I
    ∃ r : ℕ, ∀ j : ℤ,
      let M := DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) j
      letI : Module k M := Module.compHom M (algebraMap k (P k I))
      ∃ m : Module (Layer k I r) M,
        letI : Module (Layer k I r) M := m
        (∀ (a₀ : P k I) (x : M),
          Adic.cut (k:=k) (ContactFormal.Series.coordIdeal k I) r a₀ • x = a₀ • x) ∧
        Nonempty ((P K I ⊗[P k I] M) ≃ₗ[k] (K ⊗[k] M)) := by
  classical
  letI : Algebra (P k I) (P K I) := Z2.originalCompletedCoefficientAlgebra21 k K I
  letI : IsScalarTower k (P k I) (P K I) := Z2.originalCompletedCoefficientTower21 k K I
  obtain ⟨r,hr⟩ := actualTransportedRightLiteralCohomJetModule21 s p a hF sq hb order qR Y Z hZ
  refine ⟨r,fun j => ?_⟩
  let M := DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) j
  obtain ⟨m,hAJ,hkJ,hcut⟩ := hr j
  letI : Module (Layer k I r) M := m
  letI : Module k M := Module.compHom M (algebraMap k (P k I))
  letI : IsScalarTower (P k I) (Layer k I r) M := hAJ
  letI : IsScalarTower k (Layer k I r) M := hkJ
  letI : IsScalarTower k (P k I) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact ⟨m,hcut,⟨Z2.originalCompletedJetModuleComparison21 k K I r M⟩⟩

#print axioms actualTransportedRightLiteralCohomJetBaseChange21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
