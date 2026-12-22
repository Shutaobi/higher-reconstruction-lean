import D5GeoKMFrameProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! The exact first residual head chart over the original D₅ v-chart, localized
at its actual ordered Cartan product. The graph-closure identification and the
assertion that any scheme covers X_c are separate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
open scoped BigOperators
open Polynomial (C X)
universe u

private theorem elementary1 {K : Type u} [Field K] {c : K}
    (b : Fin 5 → Local.BaseRing c) :
    elementary (c := c) b 1 = b 0 + b 1 + b 2 + b 3 + b 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 1 =
      { { 0 }, { 1 }, { 2 }, { 3 }, { 4 } } := by decide
  rw [elementary, h]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.prod_singleton]
  ring

private theorem elementary2 {K : Type u} [Field K] {c : K}
    (b : Fin 5 → Local.BaseRing c) :
    elementary (c := c) b 2 = b 0 * b 1 + b 0 * b 2 + b 0 * b 3 + b 0 * b 4 + b 1 * b 2 + b 1 * b 3 + b 1 * b 4 + b 2 * b 3 + b 2 * b 4 + b 3 * b 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 2 =
      { { 0, 1 }, { 0, 2 }, { 0, 3 }, { 0, 4 }, { 1, 2 }, { 1, 3 }, { 1, 4 }, { 2, 3 }, { 2, 4 }, { 3, 4 } } := by decide
  rw [elementary, h]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]
  ring

private theorem elementary3 {K : Type u} [Field K] {c : K}
    (b : Fin 5 → Local.BaseRing c) :
    elementary (c := c) b 3 = b 0 * b 1 * b 2 + b 0 * b 1 * b 3 + b 0 * b 1 * b 4 + b 0 * b 2 * b 3 + b 0 * b 2 * b 4 + b 0 * b 3 * b 4 + b 1 * b 2 * b 3 + b 1 * b 2 * b 4 + b 1 * b 3 * b 4 + b 2 * b 3 * b 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 3 =
      { { 0, 1, 2 }, { 0, 1, 3 }, { 0, 1, 4 }, { 0, 2, 3 }, { 0, 2, 4 }, { 0, 3, 4 }, { 1, 2, 3 }, { 1, 2, 4 }, { 1, 3, 4 }, { 2, 3, 4 } } := by decide
  rw [elementary, h]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]
  ring

private theorem elementary4 {K : Type u} [Field K] {c : K}
    (b : Fin 5 → Local.BaseRing c) :
    elementary (c := c) b 4 = b 0 * b 1 * b 2 * b 3 + b 0 * b 1 * b 2 * b 4 + b 0 * b 1 * b 3 * b 4 + b 0 * b 2 * b 3 * b 4 + b 1 * b 2 * b 3 * b 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 4 =
      { { 0, 1, 2, 3 }, { 0, 1, 2, 4 }, { 0, 1, 3, 4 }, { 0, 2, 3, 4 }, { 1, 2, 3, 4 } } := by decide
  rw [elementary, h]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]
  ring

section Actual
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z^2 = -1})

abbrev VChart := Chart (actual c i)

def vChartScalar : Local.BaseRing c →+* VChart c i :=
  (Ideal.Quotient.mk (relations (actual c i))).comp C

def vChartRoot (j : Fin 5) : VChart c i :=
  vChartScalar c i (frameArcCoeff c j)

def headFactor (j : Fin 5) : VChart c i :=
  coord (actual c i) + vChartRoot c i j

def headPv : VChart c i := ∏ j : Fin 5, headFactor c i j

def headTailQ : VChart c i := ∏ j : Fin 4, headFactor c i j.succ

theorem headPv_split : headPv c i = headFactor c i 0 * headTailQ c i := by
  unfold headPv headTailQ
  exact Fin.prod_univ_succ (headFactor c i)

theorem actual_head_product_restrict :
    algebraMap (VChart c i) (Overlap (actual c i)) (headPv c i) =
      residualProduct (actual c i) (frameArcCoeff c) := by
  rw [headPv, residualProduct]
  calc
    _ = ∏ j : Fin 5, algebraMap (VChart c i) (Overlap (actual c i)) (headFactor c i j) :=
      map_prod (algebraMap (VChart c i) (Overlap (actual c i))).toMonoidHom
        (headFactor c i) Finset.univ
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      exact map_add (algebraMap (VChart c i) (Overlap (actual c i)))
        (coord (actual c i)) (vChartRoot c i j)

private def baseY : Local.BaseRing c :=
  -Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.X V.z)

private def baseZ : Local.BaseRing c :=
  -Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.X V.y)

private def baseP : Local.BaseRing c :=
  (baseZ c)^2 - elementary (c := c) (frameArcCoeff c) 2 * baseZ c +
    elementary (c := c) (frameArcCoeff c) 4

private def baseS : Local.BaseRing c :=
  elementary (c := c) (frameArcCoeff c) 1 * baseZ c -
    elementary (c := c) (frameArcCoeff c) 3

private def vSigma (n : ℕ) : VChart c i :=
  vChartScalar c i (elementary (c := c) (frameArcCoeff c) n)

private def zHat : VChart c i := vChartScalar c i (baseZ c)

private def zP : VChart c i :=
  zHat c i ^ 2 - vSigma c i 2 * zHat c i + vSigma c i 4

private def zQ : VChart c i :=
  zHat c i * (vSigma c i 1 * zHat c i - vSigma c i 3) +
    vChartScalar c i (Weyl.orbitProduct (frameArcCoeff c))

def headG : VChart c i :=
  (coord (actual c i) + vSigma c i 1) * (zHat c i - coord (actual c i)^2) -
    vSigma c i 2 * coord (actual c i) - vSigma c i 3

def headXPrime : VChart c i :=
  vChartScalar c i (actual c i).b + 2 * headG c i

def headYPrime : VChart c i := zHat c i + coord (actual c i)^2

private theorem chart_relation_one :
    vChartScalar c i (actual c i).a =
      coord (actual c i) * vChartScalar c i (actual c i).b := by
  apply sub_eq_zero.mp
  let q : Polynomial (Local.BaseRing c) →+* VChart c i :=
    Ideal.Quotient.mk (relations (actual c i))
  change q (C (actual c i).a) - q X * q (C (actual c i).b) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem chart_relation_two :
    coord (actual c i) * vChartScalar c i (actual c i).c +
      vChartScalar c i (actual c i).e = 0 := by
  let q : Polynomial (Local.BaseRing c) →+* VChart c i :=
    Ideal.Quotient.mk (relations (actual c i))
  change q X * q (C (actual c i).c) + q (C (actual c i).e) = 0
  rw [← map_mul, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem chart_C :
    vChartScalar c i (actual c i).c =
      vChartScalar c i (actual c i).a + 2 * zP c i := by
  let h : Local.BaseRing c :=
    Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.C i.val * MvPowerSeries.X V.x)
  have p : (actual c i).c = (actual c i).a + 2 * baseP c := by
    change h + baseP c = (h - baseP c) + 2 * baseP c
    ring
  rw [p]
  simp only [map_add, map_mul, map_ofNat, baseP, map_sub, map_pow, zP, zHat, vSigma]

private theorem chart_D :
    vChartScalar c i (actual c i).e =
      vChartScalar c i (actual c i).b * zHat c i + 2 * zQ c i := by
  have p : (actual c i).e = (actual c i).b * baseZ c +
      2 * (baseZ c * baseS c + Weyl.orbitProduct (frameArcCoeff c)) := by
    change baseZ c * (baseY c + baseS c) + 2 * Weyl.orbitProduct (frameArcCoeff c) =
      (baseY c - baseS c) * baseZ c + 2 * (baseZ c * baseS c + Weyl.orbitProduct (frameArcCoeff c))
    ring
  rw [p]
  simp only [map_add, map_mul, map_ofNat, baseS, map_sub, zQ, zHat, vSigma]

private theorem vProd_monic :
    headPv c i = coord (actual c i) * zP c i + zQ c i - headYPrime c i * headG c i := by
  have top : Weyl.orbitProduct (frameArcCoeff c) =
      ∏ j : Fin 5, frameArcCoeff c j := rfl
  rw [headPv, Fin.prod_univ_five]
  unfold headFactor zP zQ headYPrime headG vSigma
  rw [top, Fin.prod_univ_five]
  simp only [elementary1, elementary2, elementary3, elementary4,
    map_add, map_mul, vChartRoot]
  ring

theorem actual_head_factor_equation :
    headXPrime c i * headYPrime c i + 2 * headPv c i = 0 := by
  calc
    headXPrime c i * headYPrime c i + 2 * headPv c i =
        coord (actual c i) * (coord (actual c i) * vChartScalar c i (actual c i).b +
          2 * zP c i) + vChartScalar c i (actual c i).b * zHat c i + 2 * zQ c i := by
      rw [vProd_monic]
      unfold headXPrime headYPrime
      ring
    _ = coord (actual c i) * vChartScalar c i (actual c i).c +
        vChartScalar c i (actual c i).e := by
      rw [chart_C, chart_D, chart_relation_one]
      ring
    _ = 0 := chart_relation_two c i

def headIdeal : Ideal (Polynomial (VChart c i)) :=
  Ideal.span ({C (headYPrime c i) - X * C (headTailQ c i),
    C (headXPrime c i) * X + C (2 * headFactor c i 0)} :
    Set (Polynomial (VChart c i)))

abbrev Head := Polynomial (VChart c i) ⧸ headIdeal c i

def headMk : Polynomial (VChart c i) →+* Head c i :=
  Ideal.Quotient.mk (headIdeal c i)

def headScalar : VChart c i →+* Head c i := (headMk c i).comp C

def headW : Head c i := headMk c i X

private theorem head_chart_relation :
    headScalar c i (headYPrime c i) = headW c i * headScalar c i (headTailQ c i) := by
  apply sub_eq_zero.mp
  change headMk c i (C (headYPrime c i)) - headMk c i X *
    headMk c i (C (headTailQ c i)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

def headPvImage : Head c i := headScalar c i (headPv c i)

abbrev VPrincipal := Localization.Away (headPv c i)
abbrev HeadPrincipal := Localization.Away (headPvImage c i)

def inVPrincipal : VChart c i →+* VPrincipal c i := algebraMap _ _
def inHeadPrincipal : Head c i →+* HeadPrincipal c i := algebraMap _ _

def vScalarInHeadPrincipal : VChart c i →+* HeadPrincipal c i :=
  (inHeadPrincipal c i).comp (headScalar c i)

def headTailInvOnV : VPrincipal c i :=
  inVPrincipal c i (headFactor c i 0) *
    IsLocalization.Away.invSelf (S := VPrincipal c i) (headPv c i)

theorem head_tail_unit :
    inVPrincipal c i (headTailQ c i) * headTailInvOnV c i = 1 := by
  unfold headTailInvOnV
  rw [← mul_assoc, mul_comm (inVPrincipal c i (headTailQ c i)),
    ← map_mul, ← headPv_split]
  exact IsLocalization.Away.mul_invSelf (S := VPrincipal c i) (headPv c i)

def headWOnV : VPrincipal c i := inVPrincipal c i (headYPrime c i) * headTailInvOnV c i

private def headEval : Polynomial (VChart c i) →+* VPrincipal c i :=
  Polynomial.eval₂RingHom (inVPrincipal c i) (headWOnV c i)

private theorem headEval_C (a : VChart c i) :
    headEval c i (C a) = inVPrincipal c i a := by
  simp only [headEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

private theorem headEval_X : headEval c i X = headWOnV c i := by
  simp only [headEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem headValueFirst {B : Type u} [CommRing B]
    (y q qi : B) (hq : q * qi = 1) : y - (y * qi) * q = 0 := by
  rw [mul_assoc y qi q, mul_comm qi q, hq, mul_one, sub_self]

private theorem headValueSecond {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x y p a q : A) (qi : B)
    (hp : p = a * q) (he : x * y + 2 * p = 0) (hq : f q * qi = 1) :
    f x * (f y * qi) + f (2 * a) = 0 := by
  have splitValue : f (2 * p) = f ((2 * a) * q) :=
    (congrArg (fun s : A => f (2 * s)) hp).trans
      (congrArg f ((mul_assoc (2 : A) a q).symm))
  have heImage : f x * f y + f (2 * p) = 0 := by
    simpa only [f.map_add, f.map_mul, f.map_zero] using congrArg f he
  have h : f x * f y + f (2 * a) * f q = 0 := by
    calc
      _ = f x * f y + f ((2 * a) * q) :=
        congrArg (fun s : B => f x * f y + s) (f.map_mul (2 * a) q).symm
      _ = f x * f y + f (2 * p) :=
        congrArg (fun s : B => f x * f y + s) splitValue.symm
      _ = 0 := heImage
  calc
    f x * (f y * qi) + f (2 * a) = (f x * f y + f (2 * a) * f q) * qi := by
      rw [add_mul, mul_assoc (f x) (f y) qi, mul_assoc (f (2 * a)) (f q) qi, hq, mul_one]
    _ = 0 := by rw [h, zero_mul]

private theorem headEval_kills : headIdeal c i ≤ RingHom.ker (headEval c i) := by
  apply Ideal.span_le.mpr
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl
  · apply RingHom.mem_ker.mpr
    rw [(headEval c i).map_sub (C (headYPrime c i)) (X * C (headTailQ c i)),
      (headEval c i).map_mul X (C (headTailQ c i)), headEval_C c i (headYPrime c i),
      headEval_X c i, headEval_C c i (headTailQ c i), headWOnV]
    exact headValueFirst (inVPrincipal c i (headYPrime c i))
      (inVPrincipal c i (headTailQ c i)) (headTailInvOnV c i) (head_tail_unit c i)
  · apply RingHom.mem_ker.mpr
    rw [(headEval c i).map_add (C (headXPrime c i) * X) (C (2 * headFactor c i 0)),
      (headEval c i).map_mul (C (headXPrime c i)) X, headEval_C c i (headXPrime c i),
      headEval_X c i, headEval_C c i (2 * headFactor c i 0), headWOnV]
    exact headValueSecond (inVPrincipal c i) (headXPrime c i) (headYPrime c i) (headPv c i)
      (headFactor c i 0) (headTailQ c i) (headTailInvOnV c i) (headPv_split c i)
      (actual_head_factor_equation c i) (head_tail_unit c i)

/-- Diagnostic cut: the actual graph relations map to zero with the target chart
localization held fixed at the literal original Cartan product. No comparison
or existence of a global graph, and no inverse map, enters this statement. -/
theorem actual_head_eval_kills_checked :
    headIdeal c i ≤ RingHom.ker (Polynomial.eval₂RingHom (inVPrincipal c i) (headWOnV c i)) :=
  headEval_kills c i

end Actual

#print axioms actual_head_factor_equation
#print axioms actual_head_eval_kills_checked

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
