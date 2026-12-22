import HigherReconstruction.DiagonalBRTVCWBoundedOmegaDifferential

/-! Naturality of the actual stage prepend with respect to a native
R-linear target map. Both instantiations are the literal left tensor map. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCofaceNaturality
open GenericRaw (RowAt)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

variable {M N T : Coh R}

/-- The typed instance of left tensor functoriality, including the
original atStage map on the extra target letter. -/
theorem prepend_post_stage (n t : ℕ) (f : N.M →ₗ[R] T.M) (g : RowAt k M N n t) :
    GenericRaw.prepend k (M:=M) (N:=T) n t ((atStage k (M:=N) (N:=T) t f).comp g) =
      (atStage k (M:=N) (N:=T) (t+1) f).comp (GenericRaw.prepend k (M:=M) (N:=N) n t g) := by
  let v : RowAt k N T t t := atStage k (M:=N) (N:=T) t f
  change (v.comp g).lTensor (Reduced k R) =
    (v.lTensor (Reduced k R)).comp (g.lTensor (Reduced k R))
  exact LinearMap.lTensor_comp (Reduced k R) g v

#print axioms prepend_post_stage
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCofaceNaturality
end
