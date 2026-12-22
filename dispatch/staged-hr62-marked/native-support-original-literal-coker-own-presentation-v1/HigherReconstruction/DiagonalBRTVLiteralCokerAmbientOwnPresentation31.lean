import HigherReconstruction.DiagonalBRTVAmbientProjectivePresentationMF31
import HigherReconstruction.DiagonalBRTVMatrixReal

/-! The original literal Coker itself has the length-one ambient
free resolution, not merely an ambient-presentation existence
claim for an isomorphic Coker. Recover exactly its own other
differential from the original scalar F equation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q : Factor A f)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalOddToEven_injective31 (hf : Function.Injective (fun a : A => f*a)) :
    Function.Injective Q.d₁ := by
  intro x y h
  have e : f • x = f • y := (Q.odd_sq x).symm.trans ((congrArg Q.d₀ h).trans (Q.odd_sq y))
  apply Subtype.ext
  funext i
  apply hf
  exact congrArg (fun x : Q.size.part A (-1) => x.val i) e

def literalCokerAmbientProjective31 (hf : Function.Injective (fun a : A => f*a)) :
    AmbientProjectivePresentation31 A f Q.cok := by
  letI := Q.free (0:ℤ)
  letI := Q.free (-1)
  letI := Q.finite (0:ℤ)
  letI := Q.finite (-1)
  refine { E := Q.size.part A 0
           O := Q.size.part A (-1)
           d₁ := Q.d₁
           augment := (LinearMap.range Q.d₁).mkQ
           injective := literalOddToEven_injective31 Q hf
           surjective := (LinearMap.range Q.d₁).mkQ_surjective
           exactAtE := ?_
           killed := Q.killed }
  ext x
  change (LinearMap.range Q.d₁).mkQ x = 0 ↔ x ∈ LinearMap.range Q.d₁
  exact Submodule.Quotient.mk_eq_zero _

theorem literalCokerAmbientProjective_back31 (hf : Function.Injective (fun a : A => f*a))
    (x : Q.size.part A 0) :
    (literalCokerAmbientProjective31 Q hf).backF31 x=Q.d₀ x := by
  apply literalOddToEven_injective31 Q hf
  exact ((literalCokerAmbientProjective31 Q hf).d₁_backF31_apply x).trans (Q.even x).symm

#print axioms literalOddToEven_injective31
#print axioms literalCokerAmbientProjective31
#print axioms literalCokerAmbientProjective_back31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
