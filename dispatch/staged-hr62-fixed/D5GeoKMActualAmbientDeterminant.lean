import D5GeoKMOverlap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! The literal first K–M matrix lifts to the original power-series ring.
Its determinant is minus the original equation before applying the quotient.
Only at the end is the lift identified with the already marked base matrix. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap

open scoped BigOperators
open GenericDoubleRoot Singular
universe u

section Cartan
variable {A : Type u} [CommRing A]

private def ambientSigma (b : Fin 5 → A) (n : ℕ) : A :=
  ∑ I ∈ (Finset.univ : Finset (Fin 5)).powersetCard n, ∏ j ∈ I, b j

private theorem ambientSigma1 (b : Fin 5 → A) :
    ambientSigma b 1 = b 0 + b 1 + b 2 + b 3 + b 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 1 =
      {{0},{1},{2},{3},{4}} := by decide
  rw [ambientSigma,h]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.prod_singleton]
  ring

private theorem ambientSigma2 (b : Fin 5 → A) :
    ambientSigma b 2 = b 0*b 1 + b 0*b 2 + b 0*b 3 + b 0*b 4 +
      b 1*b 2 + b 1*b 3 + b 1*b 4 + b 2*b 3 + b 2*b 4 + b 3*b 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 2 =
      {{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}} := by decide
  rw [ambientSigma,h]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.prod_insert,Finset.prod_singleton]
  ring

private theorem ambientSigma3 (b : Fin 5 → A) :
    ambientSigma b 3 = b 0*b 1*b 2 + b 0*b 1*b 3 + b 0*b 1*b 4 +
      b 0*b 2*b 3 + b 0*b 2*b 4 + b 0*b 3*b 4 + b 1*b 2*b 3 +
      b 1*b 2*b 4 + b 1*b 3*b 4 + b 2*b 3*b 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 3 =
      {{0,1,2},{0,1,3},{0,1,4},{0,2,3},{0,2,4},{0,3,4},
        {1,2,3},{1,2,4},{1,3,4},{2,3,4}} := by decide
  rw [ambientSigma,h]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.prod_insert,Finset.prod_singleton]
  ring

private theorem ambientSigma4 (b : Fin 5 → A) :
    ambientSigma b 4 = b 0*b 1*b 2*b 3 + b 0*b 1*b 2*b 4 +
      b 0*b 1*b 3*b 4 + b 0*b 2*b 3*b 4 + b 1*b 2*b 3*b 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 4 =
      {{0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4}} := by decide
  rw [ambientSigma,h]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.prod_insert,Finset.prod_singleton]
  ring

set_option maxHeartbeats 1200000 in
private theorem ambientFamilyFEval (b : Fin 5 → A) (y : A) :
    (Weyl.familyF b).eval y = y*(y^2 + ambientSigma b 2*y + ambientSigma b 4)^2 -
      (Weyl.orbitProduct b + y*(ambientSigma b 1*y + ambientSigma b 3))^2 := by
  simp only [Weyl.familyF,Polynomial.eval_prod,Weyl.orbitProduct,Fin.prod_univ_five,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    ambientSigma1,ambientSigma2,ambientSigma3,ambientSigma4]
  ring
end Cartan

variable {K : Type u} [Field K]

def kmAmbientSide (k : K) (i : {a : K // a^2 = -1}) : Side (S K) :=
  let xa : S K := MvPowerSeries.C i.val * MvPowerSeries.X V.x
  let ya : S K := -MvPowerSeries.X V.z
  let za : S K := -MvPowerSeries.X V.y
  let b := Weyl.surfaceArc k
  let p := za^2 - ambientSigma b 2 * za + ambientSigma b 4
  let s := ambientSigma b 1 * za - ambientSigma b 3
  ⟨xa-p,ya-s,xa+p,za*(ya+s)+2*Weyl.orbitProduct b⟩

private theorem ambientFamilyGEval (k : K) :
    let b := Weyl.surfaceArc k
    let y : S K := MvPowerSeries.X V.y
    (Weyl.familyG b).eval y =
      (y^2 + ambientSigma b 2*y + ambientSigma b 4)^2 -
      y*(ambientSigma b 1*y + ambientSigma b 3)^2 -
      2*Weyl.orbitProduct b*(ambientSigma b 1*y + ambientSigma b 3) := by
  let b := Weyl.surfaceArc k
  let y : S K := MvPowerSeries.X V.y
  let p := y^2 + ambientSigma b 2*y + ambientSigma b 4
  let s := ambientSigma b 1*y + ambientSigma b 3
  change (Weyl.familyG b).eval y = p^2 - y*s^2 - 2*Weyl.orbitProduct b*s
  apply X_mul_injective V.y
  change y*(Weyl.familyG b).eval y = y*(p^2 - y*s^2 - 2*Weyl.orbitProduct b*s)
  rw [Weyl.family_eval b y,ambientFamilyFEval b y,Weyl.family_zero b]
  change y*p^2 - (Weyl.orbitProduct b + y*s)^2 - (-(Weyl.orbitProduct b)^2) =
    y*(p^2 - y*s^2 - 2*Weyl.orbitProduct b*s)
  ring

theorem kmAmbientDeterminant [CharZero K] (k : K) (i : {a : K // a^2 = -1}) :
    (kmAmbientSide k i).a*(kmAmbientSide k i).c +
      (kmAmbientSide k i).b*(kmAmbientSide k i).e = -H_c k := by
  let b := Weyl.surfaceArc k
  let x : S K := MvPowerSeries.X V.x
  let y : S K := MvPowerSeries.X V.y
  let z : S K := MvPowerSeries.X V.z
  let xi : S K := MvPowerSeries.C i.val * x
  let p := (-y)^2 - ambientSigma b 2 * (-y) + ambientSigma b 4
  let s := ambientSigma b 1 * (-y) - ambientSigma b 3
  let P := y^2 + ambientSigma b 2*y + ambientSigma b 4
  let L := ambientSigma b 1*y + ambientSigma b 3
  have hp : p = P := by dsimp only [p,P]; ring
  have hs : s = -L := by dsimp only [s,L]; ring
  have hC : (MvPowerSeries.C i.val : S K)^2 = -1 := by
    rw [← map_pow (MvPowerSeries.C : K →+* S K),i.property,map_neg,map_one]
  have hxi : xi^2 = -(x^2) := by
    change (MvPowerSeries.C i.val * x)^2 = -(x^2)
    rw [mul_pow,hC,neg_one_mul]
  have hG : (Weyl.familyG b).eval y = P^2 - y*L^2 - 2*Weyl.orbitProduct b*L :=
    ambientFamilyGEval k
  change (xi-p)*(xi+p) + ((-z)-s)*((-y)*((-z)+s)+2*Weyl.orbitProduct b) = -H_c k
  rw [hp,hs]
  calc
    _ = xi^2 - y*z^2 - 2*Weyl.orbitProduct b*z -
        (P^2 - y*L^2 - 2*Weyl.orbitProduct b*L) := by ring
    _ = -Weyl.familyH b x y z := by
      rw [hxi,Weyl.familyH,hG]
      ring
    _ = _ := congrArg (fun w : S K => -w) (Weyl.surface_H k)

theorem kmAmbientSide_readback (k : K) (i : {a : K // a^2 = -1}) :
    let q : S K →+* Local.BaseRing k := Ideal.Quotient.mk (Local.equation k)
    let d := kmAmbientSide k i
    (⟨q d.a,q d.b,q d.c,q d.e⟩ : Side (Local.BaseRing k)) = actual k i := by
  have hs (n : ℕ) :
      Ideal.Quotient.mk (Local.equation k) (ambientSigma (Weyl.surfaceArc k) n) =
        elementary (c:=k) (fun j => Ideal.Quotient.mk (Local.equation k) (Weyl.surfaceArc k j)) n := by
    simp only [ambientSigma,elementary,map_sum,map_prod]
  have hP :
      Ideal.Quotient.mk (Local.equation k) (Weyl.orbitProduct (Weyl.surfaceArc k)) =
        Weyl.orbitProduct (fun j => Ideal.Quotient.mk (Local.equation k) (Weyl.surfaceArc k j)) := by
    simp only [Weyl.orbitProduct,map_prod]
  dsimp only
  simp only [kmAmbientSide,actual,map_sub,map_add,map_mul,map_neg,map_pow,map_ofNat,hs,hP]

#print axioms kmAmbientDeterminant
#print axioms kmAmbientSide_readback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
