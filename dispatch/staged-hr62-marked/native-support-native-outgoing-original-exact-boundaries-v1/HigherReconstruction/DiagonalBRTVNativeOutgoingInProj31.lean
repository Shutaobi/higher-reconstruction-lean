import HigherReconstruction.DiagonalBRTVNativeOutgoingPair31

/-! The actual inclusion of the lower row and projection to the
upper row of the original outgoing two-cochain complex. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTower DiagonalWeights
open DiagonalClasses (H cycles cls exacts)
universe u v
variable {k : Type u} [Field k] {A B : Cochain.{u,v} k}

def actualNativeOutgoingInclude31 (f : Chain A B) : Chain B (actualNativeOutgoingPair31 f) where
  app p := (0 : B.X p →ₗ[k] A.X (p+1)).prod LinearMap.id
  comm p b := by
    rw [actualNativeOutgoingPair_d31]
    apply Prod.ext
    · change A.d (p+1) 0=0
      exact map_zero _
    · change B.d p b-twist (p+1) (f.app (p+1) 0)=B.d p b
      rw [map_zero] ; simp [twist]

def actualNativeOutgoingProject31 (f : Chain A B) :
    Chain (actualNativeOutgoingPair31 f) (actualNativeStepGradeCochain31 A) where
  app _ := LinearMap.fst _ _ _
  comm _ _ := rfl

#print axioms actualNativeOutgoingInclude31
#print axioms actualNativeOutgoingProject31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
