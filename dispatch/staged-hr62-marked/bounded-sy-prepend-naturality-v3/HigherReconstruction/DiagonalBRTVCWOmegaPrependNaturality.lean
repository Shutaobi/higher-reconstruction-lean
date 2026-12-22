import HigherReconstruction.DiagonalBRTVCWBoundedOmegaDifferential
import HigherReconstruction.DiagonalBRTVSYStalkGenericTensorDescend

/-! Naturality of the actual stage prepend with respect to a native
R-linear target map. Both instantiations are the literal left tensor map. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCofaceNaturality
open scoped TensorProduct
open GenericRaw (RowAt)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

variable {M N T : Coh R}

/-- The typed instance of left tensor functoriality, including the
original atStage map on the extra target letter. -/
theorem prepend_post_stage (n t : ℕ) (f : N.M →ₗ[R] T.M) (g : RowAt k M N n t) :
    GenericRaw.prepend k (M:=M) (N:=T) n t ((atStage k (M:=N) (N:=T) t f).comp g) =
      (atStage k (M:=N) (N:=T) (t+1) f).comp (GenericRaw.prepend k (M:=M) (N:=N) n t g) := by
  apply GenericTensorDescend.ext_packed k R M (stage k T (t+1)) (n+1)
  intro w x
  change GenericRaw.prepend k (M:=M) (N:=T) n t ((atStage k (M:=N) (N:=T) t f).comp g)
      (GenericRaw.pack k M (n+1) w x) =
    atStage k (M:=N) (N:=T) (t+1) f
      (GenericRaw.prepend k (M:=M) (N:=N) n t g (GenericRaw.pack k M (n+1) w x))
  rw [GenericRaw.pack_succ, GenericRaw.prepend_pure, GenericRaw.prepend_pure]
  let y : stage k N t := g (GenericRaw.pack k M n (Fin.tail w) x)
  change letter k (w 0) ⊗ₜ[k] atStage k (M:=N) (N:=T) t f y =
    transition k (M:=N) (N:=T) t (atStage k (M:=N) (N:=T) t f) (letter k (w 0) ⊗ₜ[k] y)
  exact (transition_pure k t (atStage k (M:=N) (N:=T) t f) (letter k (w 0)) y).symm

#print axioms prepend_post_stage
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCofaceNaturality
end
