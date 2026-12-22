import HigherReconstruction.DiagonalShiftRowsSelectedLHNativeNegComposition21

/-! The differential and both operands stay on their actual selected Hom
blocks. This is the signed Leibniz field needed by Characteristic.RawDG
for the same negative native composition, not a premise of transfer. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

private theorem selectedLHNativeLeibnizTwist21 {V : Type} [AddCommGroup V] [Module k V]
    (p : ℤ) (x : V) : DiagonalWeights.twist p x = koszulSign k p • x := by
  by_cases h : p%2 = 0 <;> simp [DiagonalWeights.twist, koszulSign, h]

theorem selectedLHNegComposition_leibnizPath21 (i j l : Slot.{0}) (p q : ℤ)
    (x : (Ch S i j).X p) (y : (Ch S j l).X q) :
    unary (raw S) (selectedLHNegComposition21 S (encode S i j p x) (encode S j l q y)) =
      selectedLHNegComposition21 S (unary (raw S) (encode S i j p x)) (encode S j l q y) +
        koszulSign k p • selectedLHNegComposition21 S (encode S i j p x)
          (unary (raw S) (encode S j l q y)) := by
  rw [selectedLHNegComposition_composable21 S i j l p q, map_neg,
    differential S i l (p+q), differential S i j p, differential S j l q,
    selectedLHNegComposition_composable21 S i j l (p+1) q,
    selectedLHNegComposition_composable21 S i j l p (q+1)]
  let xx := (Ch S i j).d p x
  let yy := (Ch S j l).d q y
  have leftDegree (n : ℤ) (e : (p+1)+q=n) :
      encode S i l n (D.dg.m e xx y) = encode S i l ((p+1)+q) (D.dg.m rfl xx y) := by
    subst n
    rfl
  have rightDegree (n : ℤ) (e : p+(q+1)=n) :
      encode S i l n (D.dg.m e x yy) = encode S i l (p+(q+1)) (D.dg.m rfl x yy) := by
    subst n
    rfl
  let e₁ : (p+1)+q=p+q+1 := by omega
  let e₂ : p+(q+1)=p+q+1 := by omega
  let v₁ : (Ch S i l).X (p+q+1) := D.dg.m e₁ xx y
  let v₂ : (Ch S i l).X (p+q+1) := D.dg.m e₂ x yy
  have h : (Ch S i l).d (p+q) (D.dg.m rfl x y) =
      v₁ + DiagonalWeights.twist p v₂ :=
    D.dg.leibniz (show p+q=p+q from rfl) x y
  rw [← leftDegree (p+q+1) e₁, ← rightDegree (p+q+1) e₂,
    ← linear_apply, ← linear_apply, ← linear_apply]
  have ht : DiagonalWeights.twist p v₂ = koszulSign k p • v₂ :=
    selectedLHNativeLeibnizTwist21 (k := k) p v₂
  rw [ht] at h
  change -(linear S i l (p+q+1) ((Ch S i l).d (p+q) (D.dg.m rfl x y))) =
    -(linear S i l (p+q+1) v₁) + koszulSign k p • (-(linear S i l (p+q+1) v₂))
  calc
    _ = -(linear S i l (p+q+1) (v₁ + koszulSign k p • v₂)) :=
      congrArg (fun z : (Ch S i l).X (p+q+1) => -(linear S i l (p+q+1) z)) h
    _ = _ := by rw [map_add, map_smul, neg_add, smul_neg]

theorem selectedLHNegComposition_leibniz21 (a : Letter S) (y : Letters k (Letter S)) :
    unary (raw S) (selectedLHNegComposition21 S (Finsupp.single a 1) y) =
      selectedLHNegComposition21 S (unary (raw S) (Finsupp.single a 1)) y +
        koszulSign k (g S a+1) • selectedLHNegComposition21 S (Finsupp.single a 1)
          (unary (raw S) y) := by
  rcases a with ⟨⟨i,j⟩,p,a⟩
  let A : Letters k (Letter S) := Finsupp.single (pos S i j p a) 1
  let u := unary (raw S)
  let m := selectedLHNegComposition21 S
  have d : g S (pos S i j p a)+1 = p := sub_add_cancel p 1
  have e : u.comp (m A) = m (u A) + koszulSign k p • (m A).comp u := by
    apply HHBarMap.ext_letter
    intro b
    rcases b with ⟨⟨l,t⟩,q,b⟩
    change u (m A (Finsupp.single (pos S l t q b) 1)) =
      m (u A) (Finsupp.single (pos S l t q b) 1) +
        koszulSign k p • m A (u (Finsupp.single (pos S l t q b) 1))
    dsimp only [A,u,m]
    simp only [← encode_atom]
    by_cases h : l = j
    · subst l
      exact selectedLHNegComposition_leibnizPath21 S i j t p q (B S i j p a) (B S j t q b)
    · rw [selectedLHNegComposition_broken21 S i j l t p q h, map_zero,
        differential S i j p, differential S l t q,
        selectedLHNegComposition_broken21 S i j l t (p+1) q h,
        selectedLHNegComposition_broken21 S i j l t p (q+1) h, smul_zero, add_zero]
  change u (m A y) = m (u A) y + koszulSign k (g S (pos S i j p a)+1) • m A (u y)
  rw [d]
  exact LinearMap.congr_fun e y

#print axioms selectedLHNegComposition_leibnizPath21
#print axioms selectedLHNegComposition_leibniz21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
