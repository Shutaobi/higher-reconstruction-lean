import HigherReconstruction.DiagonalBRTVQuotientModel
import HigherReconstruction.DiagonalCohomology

/-! Lifting an actual closed reference row backwards along a specified
Hom quasi-isomorphism. The normalization names the existing projected
cohomology class, not a representative on the original target. The
output includes the actual degree -1 witness in the reference Hom. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open PointRecovery.Morita (Category)
open DiagonalRight DiagonalTower DiagonalEnriched
open DiagonalClasses (cycles cls cls_eq onCycles onH onH_cls onH_bij)
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {S : Category.{u,u,u+1} k} (P : Projection R S) {M N : Coh R}

local notation "D₀" => S.dg.hom (P.atModule M) (P.atModule N)

theorem rep_of_backwardQuasi31 {W : Cochain.{u,u} k}
    (G : Chain D₀ W) (hG : Quasi G) (f : M.M →ₗ[R] N.M) (w : cycles W 0)
    (hnorm : onH G 0 (P.fromMap (M:=M) (N:=N) f) = cls W 0 w) :
    ∃ z : cycles D₀ 0, cls D₀ 0 z = P.fromMap (M:=M) (N:=N) f ∧
      ∃ b : W.X (-1), W.d (-1) b = w.val - G.app 0 z.val := by
  obtain ⟨z₀, hz₀, hb⟩ := boundary_lift G hG w.val w.property
  let z : cycles D₀ 0 := ⟨z₀,hz₀⟩
  have hb' : w.val - (onCycles G 0 z).val ∈ boundaries W 0 := hb
  have hcls : cls W 0 (onCycles G 0 z) = cls W 0 w :=
    ((cls_eq w (onCycles G 0 z)).mpr hb').symm
  have hprojected : cls D₀ 0 z = P.fromMap (M:=M) (N:=N) f :=
    (onH_bij G hG 0).1 ((onH_cls G z).trans (hcls.trans hnorm.symm))
  let y : W.X ((-1:ℤ)+1) := by
    change W.X 0
    exact w.val - G.app 0 z.val
  have hy : y ∈ boundaries W ((-1:ℤ)+1) := by
    change w.val - G.app 0 z.val ∈ boundaries W 0
    exact hb
  obtain ⟨b, hh⟩ := (boundary_at (D:=W) (n:=(-1:ℤ)) y).mp hy
  exact ⟨z, hprojected, b, hh⟩

#print axioms rep_of_backwardQuasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
