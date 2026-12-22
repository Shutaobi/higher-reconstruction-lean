import HigherReconstruction.DiagonalBRTVNativeCochainCoefficientTensor21
import HigherReconstruction.DiagonalBRTVLiteralMatrixSlotTensorDifferential21

/-! Identify the tensor of the original Upper Hom cochain with the
original Upper Hom of the coefficient-refolded labels. This is the
actual degreewise matrix equivalence, and uses neither flatness nor a
categorical functor that would have to preserve coefficient actions. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalTower (Chain Quasi)
open Characteristic.Upper (H Ar)
open DiagonalEnriched.NativeCoefficientTensor21 (nativeCoefficientTensor21)
open scoped TensorProduct
universe u v w
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {F : A}
local notation "g₀" => algebraMap A B

def literalNativeHomCoefficientTensorEquiv21 (Q T : Label F) (n : ℤ) :
    (B ⊗[A] Ar (castProbe Q) (castProbe T) n) ≃ₗ[B]
      Ar (castProbe (literalEntryCoeffLabel21 g₀ Q)) (castProbe (literalEntryCoeffLabel21 g₀ T)) n :=
  (LinearEquiv.baseChange (R:=A) (A:=B) (M:=_) (N:=_) (equiv (castProbe Q) (castProbe T) n)).trans
    ((literalSlotTensorEquiv21 (A:=A) (B:=B) Q.down.size T.down.size n).trans
      (equiv (castProbe (literalEntryCoeffLabel21 g₀ Q)) (castProbe (literalEntryCoeffLabel21 g₀ T)) n).symm)

theorem literalNativeHomCoefficientTensor_tmul_slot21 (Q T : Label F) (n : ℤ)
    (b : B) (x : Ar (castProbe Q) (castProbe T) n) :
    equiv (castProbe (literalEntryCoeffLabel21 g₀ Q)) (castProbe (literalEntryCoeffLabel21 g₀ T)) n
      (literalNativeHomCoefficientTensorEquiv21 Q T n (b ⊗ₜ[A] x)) =
    b • literalEntryCoeffSlot21 g₀ Q.down.size T.down.size n (equiv (castProbe Q) (castProbe T) n x) := by
  let e₁ := equiv (castProbe (literalEntryCoeffLabel21 g₀ Q)) (castProbe (literalEntryCoeffLabel21 g₀ T)) n
  change e₁ (e₁.symm (literalSlotTensorEquiv21 (A:=A) (B:=B) Q.down.size T.down.size n
    (b ⊗ₜ[A] equiv (castProbe Q) (castProbe T) n x))) = _
  rw [e₁.apply_symm_apply]
  exact literalSlotTensorEquiv_tmul21 Q.down.size T.down.size n b _

variable {k : Type v} {K : Type w} [Field k] [Field K]

theorem literalNativeHomCoefficientTensor_comm21 (φ : k →+* A) (ψ : K →+* B)
    (Q T : Label F) (n : ℤ) (t : B ⊗[A] Ar (castProbe Q) (castProbe T) n) :
    (H (castProbe (literalEntryCoeffLabel21 g₀ Q)) (castProbe (literalEntryCoeffLabel21 g₀ T))).d n
      (literalNativeHomCoefficientTensorEquiv21 Q T n t) =
    literalNativeHomCoefficientTensorEquiv21 Q T (n+1)
      (((H (castProbe Q) (castProbe T)).d n).baseChange B t) := by
  let Q₁ := literalEntryCoeffLabel21 g₀ Q
  let T₁ := literalEntryCoeffLabel21 g₀ T
  let C := H (castProbe Q) (castProbe T)
  let D := H (castProbe Q₁) (castProbe T₁)
  let e (j : ℤ) := equiv (castProbe Q) (castProbe T) j
  let e₁ (j : ℤ) := equiv (castProbe Q₁) (castProbe T₁) j
  let E (j : ℤ) := literalSlotTensorEquiv21 (A:=A) (B:=B) Q.down.size T.down.size j
  let y := (e n).toLinearMap.baseChange B t
  have hin : (literalMatrixSlotDifferential21 Q T n).comp (e n).toLinearMap =
      (e (n+1)).toLinearMap.comp (C.d n) := by
    apply LinearMap.ext
    intro z
    change e (n+1) (C.d n ((e n).symm (e n z))) = e (n+1) (C.d n z)
    rw [(e n).symm_apply_apply]
  have hleft : (literalMatrixSlotDifferential21 Q T n).baseChange B y =
      (e (n+1)).toLinearMap.baseChange B ((C.d n).baseChange B t) := by
    have h := congrArg (LinearMap.baseChange (R:=A) B) hin
    simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply] using DFunLike.congr_fun h t
  have hs := DFunLike.congr_fun (literalMatrixSlotTensorDifferential_comm21 φ ψ Q T n) y
  change E (n+1) ((literalMatrixSlotDifferential21 Q T n).baseChange B y) =
    literalMatrixSlotDifferential21 Q₁ T₁ n (E n y) at hs
  apply (e₁ (n+1)).injective
  change e₁ (n+1) (D.d n ((e₁ n).symm (E n y))) =
    e₁ (n+1) ((e₁ (n+1)).symm (E (n+1) ((e (n+1)).toLinearMap.baseChange B ((C.d n).baseChange B t))))
  rw [(e₁ (n+1)).apply_symm_apply]
  exact hs.symm.trans (congrArg (E (n+1)) hleft)

def literalNativeHomCoefficientTensorChain21 (φ : k →+* A) (ψ : K →+* B) (Q T : Label F) :
    Chain (nativeCoefficientTensor21 B (H (castProbe Q) (castProbe T)))
      (H (castProbe (literalEntryCoeffLabel21 g₀ Q)) (castProbe (literalEntryCoeffLabel21 g₀ T))) where
  app n := (literalNativeHomCoefficientTensorEquiv21 Q T n).toLinearMap
  comm := literalNativeHomCoefficientTensor_comm21 φ ψ Q T

theorem literalNativeHomCoefficientTensorChain_quasi21 (φ : k →+* A) (ψ : K →+* B)
    (Q T : Label F) : Quasi (literalNativeHomCoefficientTensorChain21 φ ψ Q T) := by
  let C := nativeCoefficientTensor21 B (H (castProbe Q) (castProbe T))
  let D := H (castProbe (literalEntryCoeffLabel21 g₀ Q)) (castProbe (literalEntryCoeffLabel21 g₀ T))
  let j : Chain C D := literalNativeHomCoefficientTensorChain21 φ ψ Q T
  have hb (n : ℤ) : Function.Bijective (j.app n) := (literalNativeHomCoefficientTensorEquiv21 Q T n).bijective
  change Quasi j
  constructor
  · intro n y hy
    obtain ⟨x,hx⟩ := (hb (n+1)).surjective y
    have hc : C.d (n+1) x = 0 := by
      apply (hb (n+1+1)).injective
      rw [map_zero,← j.comm,hx]
      exact hy
    exact ⟨x,hc,0,by rw [map_zero,add_zero,hx]⟩
  · intro n x _ h
    obtain ⟨y,hy⟩ := h
    obtain ⟨a,ha⟩ := (hb n).surjective y
    refine ⟨a,(hb (n+1)).injective ?_⟩
    exact (j.comm n a).symm.trans ((congrArg (D.d n) ha).trans hy)

#print axioms literalNativeHomCoefficientTensor_tmul_slot21
#print axioms literalNativeHomCoefficientTensor_comm21
#print axioms literalNativeHomCoefficientTensorChain_quasi21

end HigherReconstruction.PointRecovery.Morita.Z2
end
