import HigherReconstruction.D5GeoKernelChart
import HigherReconstruction.IQDual

/-! D92a: carry the original source actions through the same Booth and period.
The source multiplication has its exact name, not the polynomial multiply.
Elaborate the two potentially expensive steps over abstract R, then specialize. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic PeriodFold
open PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.Modifying
open ResidueDual ResidueDual.Series
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
universe u
set_option maxRecDepth 6500
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 125000

section Source
variable {K Λ R : Type u} [Field K] [Ring Λ] [Algebra K Λ] [Ring R] [Algebra K R]
  {L : AlgebraDG K} (W : HAdjoin.Data K Λ) (e : W.words.fragment.H0 ≃ₐ[K] R)
  (b : Booth (full W) L) (p : Period L) (m : Mark L R)
  (mark : ∀ a, e (fullH0 W a) = m.label (b.xi.onH 0 a))

include mark in
private theorem wordInverseLeft81 (l : W.words.fragment.H0) (v : (p.folded m).B) :
    (Along.odd b p m).symm ((p.folded m).L (e l) v) =
    PeriodFold.multiply (L:=full W) ((fullH0 W).symm l) ((Along.odd b p m).symm v) rfl := by
  apply (Along.odd b p m).injective
  rw [BarRead.lift_mark W b m e mark l, Along.odd_left]
  simp only [LinearEquiv.apply_symm_apply]

include mark in
private theorem wordInverseRight81 (l : W.words.fragment.H0) (v : (p.folded m).B) :
    (Along.odd b p m).symm ((p.folded m).D (e l) v) =
    PeriodFold.multiply (L:=full W) ((Along.odd b p m).symm v) ((fullH0 W).symm l) rfl := by
  apply (Along.odd b p m).injective
  rw [BarRead.lift_mark W b m e mark l, Along.odd_right]
  simp only [LinearEquiv.apply_symm_apply]
end Source

section Reduced
variable {K R : Type u} [Field K] [Ring R] [Algebra K R] [Algebra (O K) R]
  [IsScalarTower K (O K) R] [Module.Finite K (R ⧸ atX K R)] (s : Separated K R)

private def wordReducedPack81 : Pack K R where
  R := Red K R
  chart := build s

private def backPrincipal81 : Omega K (Red K R) ≃ₗ[K] (Principal K R →ₗ[K] K) :=
  Omega.unwrap.trans ((Odd.Dual.reduce s).symm.arrowCongr (LinearEquiv.refl K K))

private theorem backPrincipalLeft81 (a : R) (u : Omega K (Red K R)) (z : Principal K R) :
    backPrincipal81 s (Omega.left ((build s).q a) u) z =
      backPrincipal81 s u (onPrincipal (k:=K) (LinearMap.mulRight (O K) a) z) := by
  change Omega.unwrap u (onPrincipal (k:=K) (LinearMap.mulRight (O K) ((build s).q a))
    (Odd.Dual.reduce s z)) = Omega.unwrap u (Odd.Dual.reduce s _)
  exact congrArg (fun w => Omega.unwrap u w) (Odd.Dual.reduce_right s a z).symm

private theorem backPrincipalRight81 (a : R) (u : Omega K (Red K R)) (z : Principal K R) :
    backPrincipal81 s (Omega.right ((build s).q a) u) z =
      backPrincipal81 s u (onPrincipal (k:=K) (LinearMap.mulLeft (O K) a) z) := by
  change Omega.unwrap u (onPrincipal (k:=K) (LinearMap.mulLeft (O K) ((build s).q a))
    (Odd.Dual.reduce s z)) = Omega.unwrap u (Odd.Dual.reduce s _)
  exact congrArg (fun w => Omega.unwrap u w) (Odd.Dual.reduce_left s a z).symm

private def sourceWordFoldDual81 {Λ : Type u} [Ring Λ] [Algebra K Λ] {L : AlgebraDG K}
    (W : HAdjoin.Data K Λ) (e : W.words.fragment.H0 ≃ₐ[K] R) (b : Booth (full W) L)
    (p : Period L) (m : Mark L R)
    (mark : ∀ a, e (fullH0 W a) = m.label (b.xi.onH 0 a))
    (g : Represents W ((wordReducedPack81 s).relabel e.symm)) : Odd.Dual (p.folded m) where
  pair := (Along.odd b p m).symm.trans (g.e.trans (backPrincipal81 s))
  left a v z := by
    obtain ⟨l, hl⟩ : ∃ l : W.words.fragment.H0, e l = a := e.surjective a
    rw [← hl]
    change backPrincipal81 s (g.e ((Along.odd b p m).symm ((p.folded m).L (e l) v))) z =
      backPrincipal81 s (g.e ((Along.odd b p m).symm v)) _
    rw [wordInverseLeft81 W e b p m mark l v, g.left]
    exact backPrincipalLeft81 s (e l) (g.e ((Along.odd b p m).symm v)) z
  right a v z := by
    obtain ⟨l, hl⟩ : ∃ l : W.words.fragment.H0, e l = a := e.surjective a
    rw [← hl]
    change backPrincipal81 s (g.e ((Along.odd b p m).symm ((p.folded m).D (e l) v))) z =
      backPrincipal81 s (g.e ((Along.odd b p m).symm v)) _
    rw [wordInverseRight81 W e b p m mark l v, g.right]
    exact backPrincipalRight81 s (e l) (g.e ((Along.odd b p m).symm v)) z
end Reduced

namespace Moment.Disk.MarkedData
open GenericDoubleRoot Singular
attribute [local instance] Ordered.scalars tower Transfer.disk_finite fibre
variable {K Λ : Type u} [Field K] [Ring Λ] [Algebra K Λ] {c : K} {L : AlgebraDG K}

/-- The actual marked disk, with its own quotient by parameter torsion. -/
def originalDiskFoldDualOnWordSource81 [CharZero K] (W : HAdjoin.Data K Λ)
    (e : W.words.fragment.H0 ≃ₐ[K] Quot c) (b : Booth (full W) L)
    (p : Period L) (m : Mark L (Quot c))
    (mark : ∀ a, e (fullH0 W a) = m.label (b.xi.onH 0 a))
    (g : Represents W ((diskPack c).relabel e.symm)) : Odd.Dual (p.folded m) :=
  sourceWordFoldDual81 (separated c) W e b p m mark g

#print axioms originalDiskFoldDualOnWordSource81
end Moment.Disk.MarkedData
end HigherReconstruction.D5Contact.Formal.Geometry
end
