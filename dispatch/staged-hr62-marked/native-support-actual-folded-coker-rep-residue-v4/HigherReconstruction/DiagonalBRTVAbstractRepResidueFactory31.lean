import HigherReconstruction.DiagonalBRTVStableCoverResidueAction31

/-! Put the exact stable-cover scalar action and nonzero unit into
Rep.Residue on a fixed representative family and chosen label. The
field projections are elaborated before specializing to the actual
original Fold. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u v
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] {O : Type v}

def repResidueOfStableIdentity31 (ρ : HigherReconstruction.Periodic.Cat.Rep k R O) (K : O)
    (h : ∀ r ∈ IsLocalRing.maximalIdeal R, r • (ρ.freeCover K).identity = 0)
    (nz : (ρ.freeCover K).identity ≠ 0) :
    HigherReconstruction.Periodic.Cat.Rep.Residue ρ K :=
  ⟨stableCoverResidueAction31 (ρ.freeCover K) h,
    stableCoverResidueAction_unit31 (ρ.freeCover K) h,nz⟩

#print axioms repResidueOfStableIdentity31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
