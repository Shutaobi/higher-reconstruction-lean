import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoParentPositiveRange31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoInvariantTriples31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedChildOpenRead31
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The exact normalized triple figures on the actual strict interior
of the ordered chamber. The source configuration is the real native
four-label insertion, the target is its existing retained triple.
There is no choice of a new compactification or reliance on range
surjectivity. Both sides retain the lower reflected and true ground
label. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoGroundSide31 (j : Fin 2) : ℝ := 2*(j.val:ℝ)-1

def cf31COneTwoParentDelta31 (j : Fin 2) (X D : ℝ) : ℝ :=
  X-cf31COneTwoGroundSide31 j*D/2

def cf31COneTwoTripleRadius31 (δ H : ℝ) : ℝ :=
  Real.sqrt ((2/3:ℝ)*δ^2+2*H^2)

theorem cf31COneTwoTripleRadius_pos31 (δ H : ℝ) (hH : 0 < H) :
    0 < cf31COneTwoTripleRadius31 δ H := by
  apply Real.sqrt_pos.mpr
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sq_nonneg δ))
    (mul_pos (by norm_num) (sq_pos_of_ne_zero hH.ne'))

private theorem cf31COneTwoTripleUniv31 (j : Fin 2) :
    (Finset.univ : Finset (↥(cf31COneTwoTriple31 j).val)) =
      {cf31COneTwoTripleUpper31 j,cf31COneTwoTripleLower31 j,cf31COneTwoTripleGround31 j} := by
  ext i
  have e : i.val ∈ ({(.inl 0 : CFDoubleLabels31 0 2),.inr (.inl 0),.inr (.inr j)} :
      Finset (CFDoubleLabels31 0 2)) := i.property
  simp only [Finset.mem_insert,Finset.mem_singleton] at e
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  rcases e with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

private theorem cf31COneTwoTripleSum31 (j : Fin 2) (f : ↥(cf31COneTwoTriple31 j).val → ℝ) :
    (∑ i, f i) =
      f (cf31COneTwoTripleUpper31 j) +
        (f (cf31COneTwoTripleLower31 j) + f (cf31COneTwoTripleGround31 j)) := by
  let p := cf31COneTwoTripleUpper31 j
  let c := cf31COneTwoTripleLower31 j
  let q := cf31COneTwoTripleGround31 j
  have hp : p ∉ ({c,q} : Finset (↥(cf31COneTwoTriple31 j).val)) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    constructor <;> intro e
    · have h := congrArg (fun i : ↥(cf31COneTwoTriple31 j).val => i.val) e
      change (.inl (0:Fin 1) : CFDoubleLabels31 0 2) = .inr (.inl 0) at h
      cases h
    · have h := congrArg (fun i : ↥(cf31COneTwoTriple31 j).val => i.val) e
      change (.inl (0:Fin 1) : CFDoubleLabels31 0 2) = .inr (.inr j) at h
      cases h
  have hn : c ≠ q := by
    intro e
    have h := congrArg (fun i : ↥(cf31COneTwoTriple31 j).val => i.val) e
    change (.inr (.inl (0:Fin 1)) : CFDoubleLabels31 0 2) = .inr (.inr j) at h
    cases Sum.inr.inj h
  rw [cf31COneTwoTripleUniv31 j, Finset.sum_insert hp, Finset.sum_pair hn]

private theorem cf31COneTwoTripleCard31 (j : Fin 2) :
    (((Finset.univ : Finset (↥(cf31COneTwoTriple31 j).val)).card : ℕ) : ℝ) = 3 := by
  have hs := cf31COneTwoTripleSum31 j (fun _ => (1:ℝ))
  have h : (∑ _ : ↥(cf31COneTwoTriple31 j).val, (1:ℝ)) =
      ((Finset.univ : Finset (↥(cf31COneTwoTriple31 j).val)).card : ℝ) := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  exact h.symm.trans (hs.trans (by norm_num))

private theorem cf31COneTwoTripleOpenShape31 (j : Fin 2)
    (P : ↥(cf31COneTwoTriple31 j).val → ℝ × ℝ) (a g H : ℝ)
    (p : P (cf31COneTwoTripleUpper31 j) = (a,H))
    (c : P (cf31COneTwoTripleLower31 j) = (a,-H))
    (q : P (cf31COneTwoTripleGround31 j) = (g,0)) :
    let δ := a-g
    let ρ := cf31COneTwoTripleRadius31 δ H
    (cf31ARRTWClusterShape31 Finset.univ P (cf31COneTwoTripleUpper31 j) =
      ((δ/ρ)/3,H/ρ)) ∧
    (cf31ARRTWClusterShape31 Finset.univ P (cf31COneTwoTripleLower31 j) =
      ((δ/ρ)/3,-(H/ρ))) ∧
    (cf31ARRTWClusterShape31 Finset.univ P (cf31COneTwoTripleGround31 j) =
      (-2*(δ/ρ)/3,0)) := by
  intro δ ρ
  let m := (2*a+g)/3
  have hc : cf31ARRTWClusterCenter31 Finset.univ P = (m,0) := by
    unfold cf31ARRTWClusterCenter31
    rw [cf31COneTwoTripleCard31 j]
    apply Prod.ext
    · change (∑ i, (P i).1) / 3 = m
      rw [cf31COneTwoTripleSum31 j,p,c,q]
      change (a+(a+g))/3 = (2*a+g)/3
      ring
    · change (∑ i, (P i).2) / 3 = 0
      rw [cf31COneTwoTripleSum31 j,p,c,q]
      change (H+(-H+0))/3 = 0
      ring
  have hr : cf31ARRTWClusterRadius31 Finset.univ P = ρ := by
    unfold cf31ARRTWClusterRadius31 cf31ARRTWClusterMoment31
    rw [hc,cf31COneTwoTripleSum31 j,p,c,q]
    apply congrArg Real.sqrt
    change (a-m)^2+(H-0)^2+((a-m)^2+(-H-0)^2+((g-m)^2+(0-0)^2)) =
      (2/3:ℝ)*(a-g)^2+2*H^2
    dsimp only [m]
    ring
  refine ⟨?_,?_,?_⟩
  · unfold cf31ARRTWClusterShape31
    rw [hc,hr,p]
    apply Prod.ext
    · change ρ⁻¹*(a-m) = ((a-g)/ρ)/3
      dsimp only [m]
      rw [div_eq_mul_inv (a-g) ρ]
      ring
    · change ρ⁻¹*(H-0) = H/ρ
      rw [sub_zero,div_eq_mul_inv,mul_comm ρ⁻¹ H]
  · unfold cf31ARRTWClusterShape31
    rw [hc,hr,c]
    apply Prod.ext
    · change ρ⁻¹*(a-m) = ((a-g)/ρ)/3
      dsimp only [m]
      rw [div_eq_mul_inv (a-g) ρ]
      ring
    · change ρ⁻¹*(-H-0) = -(H/ρ)
      rw [sub_zero,div_eq_mul_inv,mul_neg,mul_comm ρ⁻¹ H]
  · unfold cf31ARRTWClusterShape31
    rw [hc,hr,q]
    apply Prod.ext
    · change ρ⁻¹*(g-m) = -2*((a-g)/ρ)/3
      dsimp only [m]
      rw [div_eq_mul_inv (a-g) ρ]
      ring
    · change ρ⁻¹*(0-0) = 0
      rw [sub_self,mul_zero]

theorem cf31COneTwoParentPositive_tripleRead31
    (j : Fin 2) (X H D : ℝ) (hH : 0 < H) (hD : 0 < D) (hM : X^2+2*H^2+D^2/2 = 1) :
    let U := cf31COneTwoParentPositiveConfig31 X H D hH hD
    let z := cf31ARRTWOpenEllipsoid31 U (cf31COneTwoTriple31 j)
    let δ := cf31COneTwoParentDelta31 j X D
    let ρ := cf31COneTwoTripleRadius31 δ H
    z.val (cf31COneTwoTripleUpper31 j) = ((δ/ρ)/3,H/ρ) ∧
    z.val (cf31COneTwoTripleLower31 j) = ((δ/ρ)/3,-(H/ρ)) ∧
    z.val (cf31COneTwoTripleGround31 j) = (-2*(δ/ρ)/3,0) := by
  intro U z δ ρ
  let B := cf31ARRTWWholeRetained31 0 2
  let T := cf31COneTwoTriple31 j
  let hTB : T.val ⊆ B.val := Finset.subset_univ _
  let P := cf31ARRTWActualChildInParent31 B T hTB (cf31ARRTWOpenEllipsoid31 U)
  have read (i : ↥T.val) : P i = cf31DoubleOpenPoint U i.val :=
    cf31COneTwoParentPositive_wholeRead31 X H D hH hD hM i.val
  let g := cf31COneTwoParentRawGround31 X D j
  have h := cf31COneTwoTripleOpenShape31 j P (X/2) g H
    (read (cf31COneTwoTripleUpper31 j)) (read (cf31COneTwoTripleLower31 j))
    (read (cf31COneTwoTripleGround31 j))
  have e : X/2-g = δ := by
    dsimp only [g,δ,cf31COneTwoParentRawGround31,cf31COneTwoParentDelta31,cf31COneTwoGroundSide31]
    ring
  dsimp only at h
  rw [e] at h
  exact ⟨(cf31ARRTWActualChildInParent_openRead31 U B T hTB _).symm.trans h.1,
    (cf31ARRTWActualChildInParent_openRead31 U B T hTB _).symm.trans h.2.1,
    (cf31ARRTWActualChildInParent_openRead31 U B T hTB _).symm.trans h.2.2⟩

#print axioms cf31COneTwoTripleRadius_pos31
#print axioms cf31COneTwoParentPositive_tripleRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
