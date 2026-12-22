import HigherReconstruction.HHAngularGraphBoundary
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)
namespace Ordinary
variable {d : ℤ} {p : Pair} {x : Exterior k I}

/-- A period grading is asserted only on the represented support. -/
def Level (P : Palette k I) (d : ℤ) (x : Exterior k I) :=
  ∀ z ∈ (P.basic.repr x).support, z.2 = d

theorem gap (P : Palette k I) (z : E P) :
    Taylor.internal P false z - Taylor.exterior P z = 2*z.2 := by
  unfold Taylor.internal Taylor.exterior wt Palette.g
  rw [step]
  omega

theorem homogeneous (P : Palette k I) (h : Hom x p) (e : p.1 - p.2 = 2*d) :
    Level P d x := by
  intro z hz
  have t := h.coord P z hz
  have a := congrArg Prod.fst t
  have b := congrArg Prod.snd t
  have r := gap P z
  dsimp only at a b
  omega

theorem Level.congruence (h : Level P d x) (L R : Module.End k (Exterior k I))
    (e : ∀ s : P.S, L (period k d • s.val) = R (period k d • s.val)) : L x = R x := by
  have r := P.basic.linearCombination_repr x
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at r
  rw [← r,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [map_smul,map_smul,P.basic_eq,Palette.even,h z hz,e]

theorem Level.derivatives (h : Level P d x) (r : ℕ) :
    (du P ^ r) x =
      (∏ t ∈ Finset.range r, (((d-t:ℤ)):k)) • (period k (-(r:ℤ)) • x) := by
  let L := (∏ t ∈ Finset.range r, (((d-t:ℤ)):k)) •
    (Unary.Monomial.scale k I (-(r:ℤ)))
  apply h.congruence (du P ^ r) L
  intro s
  have m : atZ (0 : Unit → ℤ) (C (d:k)) = (d:k) := by simp [atZ]
  rw [repeated_u P _ _ _ m r s,falling_eval _ _ _ m]
  change _ = (∏ t ∈ Finset.range r, (((d-t:ℤ)):k)) •
    (period k (-(r:ℤ)) • (period k d • s.val))
  rw [← mul_smul,periods,show -(r:ℤ)+d = d-r by omega]

theorem Level.overhit (h : Level P d x) (hd : 0 ≤ d) (r : ℕ) (hr : d < r) :
    (du P ^ r) x = 0 := by
  rw [h.derivatives]
  have e : (∏ t ∈ Finset.range r, (((d-t:ℤ)):k)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (show d.toNat < r by omega))
    rw [Int.toNat_of_nonneg hd,sub_self,Int.cast_zero]
  rw [e,zero_smul]

theorem Level.constant (h : Level P 0 x) : du P x = 0 := by
  simpa only [pow_one] using h.overhit le_rfl 1 (by decide)

theorem Level.logarithmic (h : Level P d x) : euler P x = (d:k) • x := by
  apply P.basic.repr.injective
  rw [euler_repr,map_smul]
  ext z
  rw [expWeight_apply,Finsupp.smul_apply,smul_eq_mul]
  by_cases hz : z ∈ (P.basic.repr x).support
  · rw [h z hz]
  rw [Finsupp.notMem_support_iff.mp hz,mul_zero,mul_zero]

#print axioms homogeneous
#print axioms Level.derivatives
#print axioms Level.overhit
#print axioms Level.logarithmic
end Ordinary
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
