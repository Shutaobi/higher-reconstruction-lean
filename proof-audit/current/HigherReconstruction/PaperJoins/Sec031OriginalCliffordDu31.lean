import HigherReconstruction.OddRoofAction
import HigherReconstruction.OddRoofCFSlotU

/- Source-level candidate only. A genuine even unary Hochschild cocycle is a
derivation; this detects the half in its odd sector from the ORIGINAL
even projection and deck action. It does not assert a donor Taylor map. -/
noncomputable section
namespace HigherReconstruction.OddRoof.NativeOddSector31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular
open HigherReconstruction.BarCoderivation
open HigherReconstruction.BarMarked HigherReconstruction.BarVariation
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

private theorem fixed_one_of_fst (z : Clifford k I) (hf : sigma z = z)
    (hπ : z.fst = (1 : Clifford k I).fst) : z = 1 := by
  have hn : -z.snd = z.snd := by
    simpa only [sigma_snd] using congrArg Clifford.snd hf
  have htwo : (2 : k) • z.snd = 0 := calc
    _ = z.snd + z.snd := two_smul k _
    _ = -z.snd + z.snd := congrArg (fun a => a + z.snd) hn.symm
    _ = 0 := neg_add_cancel _
  have hz : z.snd = 0 :=
    (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  exact Clifford.ext hπ (by simpa using hz)

/-- `D(Q) * Q` is determined by the even projection of `D(Q²)`:
all occurrences are in the original two-component Clifford algebra. -/
theorem original_odd_half_product31 (D : Module.End k (Clifford k I))
    (leib : ∀ x y, D (x*y) = D x*y + x*D y)
    (deck : ∀ x, sigma (D x) = D (sigma x))
    (hg : D (Q k I) ∈ grade k I (-1))
    (hπ : (D (Q k I * Q k I)).fst = (1 : Clifford k I).fst) :
    (2 : k) • (D (Q k I) * Q k I) = 1 := by
  have hq : sigma (Q k I) = -(Q k I) := by
    apply Clifford.ext
    · change (0 : Exterior k I) = -(0 : Exterior k I)
      exact neg_zero.symm
    · rfl
  have hx : sigma (D (Q k I)) = -(D (Q k I)) := by
    rw [deck, hq, map_neg]
  have hc : Q k I * D (Q k I) = D (Q k I) * Q k I := by
    have hsign : koszulSign k (-1) = -1 := by norm_num [koszulSign]
    simpa only [hsign, hx, neg_mul, neg_one_smul, neg_neg] using
      (HigherReconstruction.OddRoof.transport hg)
  have hfixed : sigma (D (Q k I * Q k I)) = D (Q k I * Q k I) := by
    rw [deck, sigma_mul, hq, neg_mul_neg]
  calc
    _ = D (Q k I) * Q k I + Q k I * D (Q k I) := by rw [two_smul, hc]
    _ = D (Q k I * Q k I) := (leib _ _).symm
    _ = 1 := fixed_one_of_fst _ hfixed hπ

/-- All original coefficients of the odd component, at once. The second
summand is the actual half-degree correction; no guessed integer power
API, chosen inverse of Q, exterior commutations, or scalar-only tests. -/
theorem original_odd_coefficient_reconstruction31 (D : Module.End k (Clifford k I))
    (leib : ∀ x y, D (x*y) = D x*y + x*D y)
    (deck : ∀ x, sigma (D x) = D (sigma x))
    (hg : D (Q k I) ∈ grade k I (-1))
    (hπ : (D (Q k I * Q k I)).fst = (1 : Clifford k I).fst)
    (a : Exterior k I) :
    (2 : k) • (D (base a * Q k I) * Q k I) =
      (2 : k) • (D (base a) * (Q k I * Q k I)) + base a := by
  have h := original_odd_half_product31 D leib deck hg hπ
  calc
    _ = (2 : k) • (D (base a) * (Q k I * Q k I)) +
        base a * ((2 : k) • (D (Q k I) * Q k I)) := by
          simp only [leib, add_mul, mul_assoc, smul_add, mul_smul_comm]
    _ = _ := by rw [h, mul_one]

#print axioms original_odd_half_product31
#print axioms original_odd_coefficient_reconstruction31
end HigherReconstruction.OddRoof.NativeOddSector31
end

/- A concrete choice on the ACTUAL Clifford object, not an arbitrary D.
The existing positive graph probes only used the even Laurent operator. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeCliffordDu31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

/-- The bare derivative on the original odd Laurent split. The correction
is HALF a period down on its second coefficient; no grading sign changes
the even derivation Leibniz rule. -/
def originalDu31 (P : Palette k I) (x : Clifford k I) : Clifford k I :=
  base (Laurent.du P x.fst) +
    base (Laurent.du P x.snd + (2 : k)⁻¹ • (period k (-1) • x.snd)) * Q k I

private theorem du_fst (P : Palette k I) (x : Clifford k I) :
    (originalDu31 P x).fst = Laurent.du P x.fst := by
  simp [originalDu31, fst_mul, base, Q]

private theorem du_snd (P : Palette k I) (x : Clifford k I) :
    (originalDu31 P x).snd =
      Laurent.du P x.snd + (2 : k)⁻¹ • (period k (-1) • x.snd) := by
  simp [originalDu31, snd_mul, base, Q]

theorem originalDu_deck31 (P : Palette k I) (x : Clifford k I) :
    sigma (originalDu31 P x) = originalDu31 P (sigma x) := by
  apply Clifford.ext
  · simp only [sigma_fst,du_fst]
  · simp only [sigma_snd,du_snd,map_neg,smul_neg]
    abel

/-- The genuine j/π square for every even coefficient, not just u. -/
theorem originalDu_even_restrict31 (P : Palette k I) (a : Exterior k I) :
    (originalDu31 P (base a)).fst = Laurent.du P a :=
  du_fst P (base a)

/-- Full negative AND positive period powers, on every original palette
basis label, including exterior-bearing coefficients. -/
theorem originalDu_odd_period_basis31 (P : Palette k I) (a : P.S) (r : ℤ) :
    (originalDu31 P (base (P.basic (a,r)) * Q k I)).snd =
      ((r : k) + (2 : k)⁻¹) • (period k (r-1) • a.val) := by
  have h : (base (P.basic (a,r)) * Q k I).snd = P.basic (a,r) := by
    simp [snd_mul,base,Q]
  rw [du_snd,h]
  calc
    _ = (r:k) • (period k (r-1) • a.val) +
        (2:k)⁻¹ • (period k (r-1) • a.val) := by
          rw [P.basic_eq]
          change Laurent.du P (period k r • a.val) +
            (2:k)⁻¹ • (period k (-1) • (period k r • a.val)) = _
          rw [Laurent.du_pure, ← mul_smul (period k (-1)) (period k r),periods,
            show (-1:ℤ)+r=r-1 by omega]
    _ = _ := (add_smul _ _ _).symm

#print axioms originalDu_even_restrict31
#print axioms originalDu_deck31
#print axioms originalDu_odd_period_basis31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeCliffordDu31
end