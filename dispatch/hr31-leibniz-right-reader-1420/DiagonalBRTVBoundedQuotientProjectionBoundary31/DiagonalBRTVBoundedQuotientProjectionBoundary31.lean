import HigherReconstruction.DiagonalBRTVQuotientModel
import HigherReconstruction.DiagonalCohomology

/-!
A projected ordinary arrow specifies a class in the existing target,
not a chosen element of its degree-zero complex. This file constructs no
representative and no replacement target.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open PointRecovery.Morita (Category)
open DiagonalClasses (cycles cls cls_eq)
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {S : Category.{u,u,u+1} k} (P : Projection R S) {M N : Coh R}

local notation "D₀" => S.dg.hom (P.atModule M) (P.atModule N)

/-- Exact ambiguity of representatives of the existing projection, in
its own target complex. Even when a first representative is supplied,
the H⁰ projection alone fixes a second one only modulo this boundary. -/
theorem fromMap_rep_iff_boundary31 (f : M.M →ₗ[R] N.M) (z z' : cycles D₀ 0)
    (hz : cls D₀ 0 z = P.fromMap (M:=M) (N:=N) f) :
    cls D₀ 0 z' = P.fromMap (M:=M) (N:=N) f ↔
      ∃ h : (D₀).X (-1), (D₀).d (-1) h = z'.val-z.val := by
  let y : (D₀).X ((-1:ℤ)+1) := by
    change (D₀).X 0
    exact z'.val-z.val
  have hb := DiagonalEnriched.boundary_at (D:=D₀) (n:=(-1:ℤ)) y
  constructor
  · intro hz'
    have hy : y ∈ DiagonalEnriched.boundaries D₀ ((-1:ℤ)+1) := by
      change z'.val-z.val ∈ DiagonalEnriched.boundaries D₀ 0
      exact (cls_eq z' z).mp (hz'.trans hz.symm)
    obtain ⟨h, hh⟩ := hb.mp hy
    refine ⟨h, ?_⟩
    change (D₀).d (-1) h = y
    exact hh
  · rintro ⟨h, hh⟩
    have hh' : (D₀).d (-1) h = y := by
      change (D₀).d (-1) h = z'.val-z.val
      exact hh
    have hy := hb.mpr ⟨h, hh'⟩
    change z'.val-z.val ∈ DiagonalEnriched.boundaries D₀ 0 at hy
    exact ((cls_eq z' z).mpr hy).trans hz

#print axioms fromMap_rep_iff_boundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
