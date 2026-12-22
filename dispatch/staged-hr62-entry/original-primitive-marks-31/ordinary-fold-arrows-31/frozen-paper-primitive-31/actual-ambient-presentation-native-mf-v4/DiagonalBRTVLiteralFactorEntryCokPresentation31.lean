import HigherReconstruction.DiagonalBRTVActualEntryCokOfAmbientPresentation31

/-! A literal MF label itself gives the exact required ambient
presentation of its actual coherent cokernel. Injectivity of the odd
column is proved by the literal d₀d₁ identity and F non-zerodividing. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxHeartbeats 850000
set_option maxRecDepth 4500

theorem literalFactorDOneInjective_of_affine31 (a : Affine F) (Q : Z2.Factor (P k I) F) :
    Function.Injective Q.d₁ := by
  intro x y h
  have hf : F • x = F • y :=
    (Q.odd_sq x).symm.trans ((congrArg Q.d₀ h).trans (Q.odd_sq y))
  apply Subtype.ext
  funext i
  exact a.nonzerodivisor (congrArg (fun z : Q.size.part (P k I) (-1) => z.val i) hf)

def nativeLiteralFactorEntryCokPresentation31 (a : Affine F) (Q : Z2.Factor (P k I) F) :
    s.AmbientPresentationOfCoh31 (s.entryCok Q) := by
  let C := s.entryCok Q
  letI : Module (P k I) C.M := Module.compHom C.M s.π.toRingHom
  let eps : Q.size.part (P k I) 0 →ₗ[P k I] C.M := {
    toFun := (LinearMap.range Q.d₁).mkQ
    map_add' := (LinearMap.range Q.d₁).mkQ.map_add
    map_smul' := by
      intro z x
      change (LinearMap.range Q.d₁).mkQ (z • x) =
        s.act (s.π z) ((LinearMap.range Q.d₁).mkQ x)
      rw [s.act_eq Q.killed, map_smul] }
  refine {
    E := Q.size.part (P k I) 0
    O := Q.size.part (P k I) (-1)
    finE := Q.finite 0
    finO := Q.finite (-1)
    projE := by letI := Q.free 0; infer_instance
    projO := by letI := Q.free (-1); infer_instance
    d₁ := Q.d₁
    augment := eps
    injective := literalFactorDOneInjective_of_affine31 a Q
    surjective := Submodule.mkQ_surjective _
    exactAtE := ?_
    killed := ?_ }
  · ext x
    change (LinearMap.range Q.d₁).mkQ x = 0 ↔ x ∈ LinearMap.range Q.d₁
    exact Submodule.Quotient.mk_eq_zero _
  · intro m
    change s.π F • m = 0
    rw [s.kill, zero_smul]

#print axioms literalFactorDOneInjective_of_affine31
#print axioms nativeLiteralFactorEntryCokPresentation31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
