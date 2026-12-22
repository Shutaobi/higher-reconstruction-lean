import HigherReconstruction.DiagonalBRTVOriginalProjectionCycleDefect31
import HigherReconstruction.DiagonalBRTVDifferentialRangeSection31

/-! Use one linear choice of preimage for the actual differential on
the precise original Hom. The existing two-arrow defect is lifted
in this very complex. No degree -2 solution or higher coherence is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTower
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
variable (S : Singularity k R)
local notation "T₀" => S.model.dg
local notation "ι" => S.coh.atModule

abbrev originalProjectionHom31 (M N : Coh R) := S.model.dg.hom (S.coh.atModule M) (S.coh.atModule N)

variable {M N P : Coh R}

def originalProjectionComposeDefect31 (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] P.M) :
    (originalProjectionHom31 S M P).X ((-1:ℤ)+1) :=
  (originalProjectionCycle31 S (M:=M) (N:=P) (g.comp f)).val -
    (T₀).m (a:=ι M) (b:=ι N) (c:=ι P) (zero_add (0:ℤ))
       (originalProjectionCycle31 S (M:=N) (N:=P) g).val
       (originalProjectionCycle31 S (M:=M) (N:=N) f).val

private def originalProjectionComposeInRange31 (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] P.M) :
    LinearMap.range ((originalProjectionHom31 S M P).d (-1)) :=
  ⟨originalProjectionComposeDefect31 S f g, originalProjectionCycle_mul_boundary31 S f g⟩

def originalProjectionComposeHomotopy31 (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] P.M) :
    (originalProjectionHom31 S M P).X (-1) :=
  differentialRangeSection31 (originalProjectionHom31 S M P) (-1)
    (originalProjectionComposeInRange31 S f g)

theorem originalProjectionComposeHomotopy_d31 (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] P.M) :
    (originalProjectionHom31 S M P).d (-1) (originalProjectionComposeHomotopy31 S f g) =
      originalProjectionComposeDefect31 S f g :=
  differentialRangeSection_d31 (originalProjectionHom31 S M P) (-1)
    (originalProjectionComposeInRange31 S f g)

theorem originalProjectionComposeHomotopy_zero31 (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] P.M)
    (h : originalProjectionComposeDefect31 S f g = 0) :
    originalProjectionComposeHomotopy31 S f g = 0 := by
  have hz : originalProjectionComposeInRange31 S f g = 0 := Subtype.ext h
  rw [originalProjectionComposeHomotopy31, hz, map_zero]

#print axioms originalProjectionComposeHomotopy_d31
#print axioms originalProjectionComposeHomotopy_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
