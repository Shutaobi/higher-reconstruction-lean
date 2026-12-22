import D5GeoKMOverlap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! The original first K–M presentation is a determinant presentation.
Keep the signed Cartan identity separate from killing the original
equation in the marked completed base. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap

open scoped BigOperators
open Polynomial (C X)
open GenericDoubleRoot Singular
universe u

variable {K : Type u} [Field K] {c : K}

private theorem bElementary1 (b : Fin 5 → Local.BaseRing c) :
    elementary (c:=c) b 1 = b 0 + b 1 + b 2 + b 3 + b 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 1 =
      {{0},{1},{2},{3},{4}} := by decide
  rw [elementary,h]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.prod_singleton]
  ring

private theorem bElementary2 (b : Fin 5 → Local.BaseRing c) :
    elementary (c:=c) b 2 = b 0*b 1 + b 0*b 2 + b 0*b 3 + b 0*b 4 +
      b 1*b 2 + b 1*b 3 + b 1*b 4 + b 2*b 3 + b 2*b 4 + b 3*b 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 2 =
      {{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}} := by decide
  rw [elementary,h]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.prod_insert,Finset.prod_singleton]
  ring

private theorem bElementary3 (b : Fin 5 → Local.BaseRing c) :
    elementary (c:=c) b 3 = b 0*b 1*b 2 + b 0*b 1*b 3 + b 0*b 1*b 4 +
      b 0*b 2*b 3 + b 0*b 2*b 4 + b 0*b 3*b 4 + b 1*b 2*b 3 +
      b 1*b 2*b 4 + b 1*b 3*b 4 + b 2*b 3*b 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 3 =
      {{0,1,2},{0,1,3},{0,1,4},{0,2,3},{0,2,4},{0,3,4},
        {1,2,3},{1,2,4},{1,3,4},{2,3,4}} := by decide
  rw [elementary,h]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.prod_insert,Finset.prod_singleton]
  ring

private theorem bElementary4 (b : Fin 5 → Local.BaseRing c) :
    elementary (c:=c) b 4 = b 0*b 1*b 2*b 3 + b 0*b 1*b 2*b 4 +
      b 0*b 1*b 3*b 4 + b 0*b 2*b 3*b 4 + b 1*b 2*b 3*b 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 4 =
      {{0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4}} := by decide
  rw [elementary,h]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.prod_insert,Finset.prod_singleton]
  ring

set_option maxHeartbeats 1200000 in
private theorem chartFamilyGPolynomial (b : Fin 5 → Local.BaseRing c) :
    Weyl.familyG b =
      (X^2 + C (elementary (c:=c) b 2) * X + C (elementary (c:=c) b 4))^2 -
      X * (C (elementary (c:=c) b 1) * X + C (elementary (c:=c) b 3))^2 -
      C (2 * Weyl.orbitProduct b) *
        (C (elementary (c:=c) b 1) * X + C (elementary (c:=c) b 3)) := by
  let p : Polynomial (Local.BaseRing c) :=
    X^2 + C (elementary (c:=c) b 2) * X + C (elementary (c:=c) b 4)
  let s : Polynomial (Local.BaseRing c) :=
    C (elementary (c:=c) b 1) * X + C (elementary (c:=c) b 3)
  let g := p^2 - X*s^2 - C (2 * Weyl.orbitProduct b) * s
  change Weyl.familyG b = g
  have hg : X * g = Weyl.familyF b - C ((Weyl.familyF b).eval 0) := by
    rw [Weyl.family_zero]
    dsimp only [g,p,s]
    simp only [Weyl.familyF,Weyl.orbitProduct,Fin.prod_univ_five,
      bElementary1,bElementary2,bElementary3,bElementary4,
      map_add,map_mul,map_pow,map_neg,map_ofNat]
    ring
  have h := (Weyl.family_relation b).trans hg.symm
  ext n
  rw [← Polynomial.coeff_X_mul _ n,h,Polynomial.coeff_X_mul]

private theorem chartFamilyGEval (b : Fin 5 → Local.BaseRing c) (y : Local.BaseRing c) :
    (Weyl.familyG b).eval y =
      (y^2 + elementary (c:=c) b 2 * y + elementary (c:=c) b 4)^2 -
      y * (elementary (c:=c) b 1*y + elementary (c:=c) b 3)^2 -
      2 * Weyl.orbitProduct b * (elementary (c:=c) b 1*y + elementary (c:=c) b 3) := by
  simpa only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C] using
    (congrArg (Polynomial.eval y) (chartFamilyGPolynomial (c:=c) b))

private theorem signedChartDet (b : Fin 5 → Local.BaseRing c)
    (x y z xi : Local.BaseRing c) (hxi : xi^2 = -(x^2)) :
    let p := (-y)^2 - elementary (c:=c) b 2 * (-y) + elementary (c:=c) b 4
    let s := elementary (c:=c) b 1 * (-y) - elementary (c:=c) b 3
    (xi-p)*(xi+p) + ((-z)-s) * ((-y)*((-z)+s)+2*Weyl.orbitProduct b) =
      -Weyl.familyH b x y z := by
  let p := (-y)^2 - elementary (c:=c) b 2 * (-y) + elementary (c:=c) b 4
  let s := elementary (c:=c) b 1 * (-y) - elementary (c:=c) b 3
  let P := y^2 + elementary (c:=c) b 2 * y + elementary (c:=c) b 4
  let S := elementary (c:=c) b 1*y + elementary (c:=c) b 3
  have hp : p = P := by dsimp only [p,P]; ring
  have hs : s = -S := by dsimp only [s,S]; ring
  change (xi-p)*(xi+p) + ((-z)-s) * ((-y)*((-z)+s)+2*Weyl.orbitProduct b) = _
  rw [hp,hs]
  calc
    _ = xi^2 - y*z^2 - 2*Weyl.orbitProduct b*z -
        (P^2 - y*S^2 - 2*Weyl.orbitProduct b*S) := by ring
    _ = _ := by
      rw [hxi,Weyl.familyH,chartFamilyGEval (c:=c)]
      change -(x^2) - y*z^2 - 2*Weyl.orbitProduct b*z -
        (P^2 - y*S^2 - 2*Weyl.orbitProduct b*S) =
        -(x^2 + y*z^2 + 2*Weyl.orbitProduct b*z + (P^2 - y*S^2 - 2*Weyl.orbitProduct b*S))
      ring

private abbrev kmBaseQ (c : K) : S K →+* Local.BaseRing c :=
  Ideal.Quotient.mk (Local.equation c)

theorem kmActualDeterminantOriginal (c : K) (i : {k : K // k^2 = -1}) :
    (actual c i).a * (actual c i).c + (actual c i).b * (actual c i).e =
      -(kmBaseQ c (Weyl.familyH (Weyl.surfaceArc c)
        (MvPowerSeries.X V.x) (MvPowerSeries.X V.y) (MvPowerSeries.X V.z))) := by
  let q := kmBaseQ c
  let b := q ∘ Weyl.surfaceArc c
  let x := q (MvPowerSeries.X V.x)
  let y := q (MvPowerSeries.X V.y)
  let z := q (MvPowerSeries.X V.z)
  let xi := q (MvPowerSeries.C i.val * MvPowerSeries.X V.x)
  have hC : q (MvPowerSeries.C i.val)^2 = -1 := by
    calc
      _ = q (MvPowerSeries.C (i.val^2)) := by
        rw [map_pow (MvPowerSeries.C : K →+* S K),map_pow q]
      _ = _ := by simp only [i.property,map_neg,map_one]
  have hxi : xi^2 = -(x^2) := by
    change (q (MvPowerSeries.C i.val * MvPowerSeries.X V.x))^2 =
      -((q (MvPowerSeries.X V.x))^2)
    rw [map_mul,mul_pow,hC,neg_one_mul]
  calc
    _ = -Weyl.familyH b x y z := signedChartDet (c:=c) b x y z xi hxi
    _ = _ := (congrArg (fun w : Local.BaseRing c => -w)
      (Weyl.map_H q (Weyl.surfaceArc c)
        (MvPowerSeries.X V.x) (MvPowerSeries.X V.y) (MvPowerSeries.X V.z))).symm

theorem kmOriginalFamilyHZero [CharZero K] (c : K) :
    kmBaseQ c (Weyl.familyH (Weyl.surfaceArc c)
      (MvPowerSeries.X V.x) (MvPowerSeries.X V.y) (MvPowerSeries.X V.z)) = 0 := by
  rw [Weyl.surface_H]
  change Ideal.Quotient.mk (Local.equation c) (H_c c) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  unfold Local.equation
  exact Ideal.subset_span (by simp)

theorem kmActualDeterminantZero [CharZero K] (c : K) (i : {k : K // k^2 = -1}) :
    (actual c i).a * (actual c i).c + (actual c i).b * (actual c i).e = 0 := by
  rw [kmActualDeterminantOriginal,kmOriginalFamilyHZero,neg_zero]

#print axioms kmActualDeterminantOriginal
#print axioms kmOriginalFamilyHZero
#print axioms kmActualDeterminantZero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
