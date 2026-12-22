import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralOnHJetFlat21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralCohomJetModule21
import HigherReconstruction.DiagonalEnhancementHom

/-! For the same carried Z, the actual raw signed coefficient chain is
quasi. Use one jet exponent at all grades, the literal induced-map equality,
and bijectivity of the two known factors as plain functions. This is a
native cochain statement, not multiplicativity, q_R scalar linearity,
transport of support to the refolded category, or a dg/Morita assertion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open DiagonalTower (Cochain Chain Quasi)
open ContactDescent.Disk SYStalk.OmegaCup31
open DiagonalClasses (cycles cls onH)
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

open scoped Pointwise
variable {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R)

theorem actualTransportedRightLiteralConstantCoefficient_quasi21
    (s : Fibre k R F) (p : ConstructedProjectiveQuartetInputs31 s)
    (a : Affine F) (hF : F ≠ 0) (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (hb : Splits F b) (order : LiteralStandardTakahashiPublished21 k s)
    (qR : Route ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)) (T₀).supported)
    (Y : (T₀).supported.Obj)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (hZ : qR.carries Z Y) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    ∀ (_ : Module.Flat A₀ B₀),
      Quasi ((actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z).val) := by
  classical
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  refine fun flat => ?_
  letI : Module.Flat A₀ B₀ := flat
  obtain ⟨r,hr⟩ := actualTransportedRightLiteralCohomJetModule21 s p a hF sq hb order qR Y Z hZ
  let D : Cochain A₀ := Z2.literalNativeScalarEnd21 Z.val
  let φ := algebraMap k A₀
  let ψ := algebraMap K B₀
  let X := DiagonalTensor.forget φ D
  let C := nativeCoefficientTensor21 K X
  let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
  let D₁ : Cochain B₀ := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
  let Y₁ := DiagonalTensor.forget ψ D₁
  let Φ : Chain C Y₁ := (actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z).val
  refine PointRecovery.Morita.Table.quasi_of_bij (D:=C) (E:=Y₁) Φ ?_
  intro j
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, j = n+1 := ⟨j-1,(sub_add_cancel j 1).symm⟩
  obtain ⟨m,hA,hk,_⟩ := hr (n+1)
  let M := DiagonalClasses.H D (n+1)
  let U := DiagonalClasses.H C (n+1)
  let V := B₀ ⊗[A₀] M
  let T := DiagonalClasses.H Y₁ (n+1)
  let L : U ≃+ V := actualTransportedRightLiteralJetClassBridge21 (K:=K) hb Z r n m hA hk
  let R₀ : V ≃+ T := Z2.literalNativeHomFlatReducedClassEquiv21 φ ψ Z.val Z.val n
  have hComp : Function.Bijective (fun x : U => R₀ (L x)) :=
    R₀.bijective.comp L.bijective
  have hEq : (fun x : U => onH (D:=C) (E:=Y₁) Φ (n+1) x) =
      (fun x : U => R₀ (L x)) :=
    funext (actualTransportedRightLiteralOnHJetFlat21 (K:=K) hb Z r n m hA hk flat)
  exact Eq.mpr (congrArg (@Function.Bijective U T) hEq) hComp

#print axioms actualTransportedRightLiteralConstantCoefficient_quasi21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
