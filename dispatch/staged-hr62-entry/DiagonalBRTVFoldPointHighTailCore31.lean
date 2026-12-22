import HigherReconstruction.DiagonalBRTVFoldPointHighFree31
import HigherReconstruction.DiagonalBRTVNativePerfectPullback31

/-! A bounded complex of the actual high Fold rows, with cochain index -m.
The common coordinate space records both parity rows, but at each
degree the wrong parity is literally zero. No exactness assertion about
the Tate low quotient or the augmentation is made in this file. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary DiagonalExterior DiagonalMixed DiagonalWeights
open ExteriorFiniteBasis DiagonalTower PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (hb : Splits F b)

abbrev PointParityRows31 := Fold.Row (point hb) 0 ⊕ Fold.Row (point hb) (-1)

def pointParityD31 : (PointParityRows31 hb → R) →ₗ[R] (PointParityRows31 hb → R) where
  toFun x := Sum.elim
    (foldReducedDOne31 s (point hb) (fun i => x (Sum.inr i)))
    (foldReducedDZero31 s (point hb) (fun i => x (Sum.inl i)))
  map_add' x y := by
    funext i
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, ← Pi.add_def, map_add]
  map_smul' a x := by
    funext i
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, ← Pi.smul_def, map_smul,
      RingHom.id_apply]

theorem pointParityD31_square (x : PointParityRows31 hb → R) :
    pointParityD31 s hb (pointParityD31 s hb x) = 0 := by
  funext i
  cases i with
  | inl i =>
    exact congrFun (foldReducedDOneDZero31 s (point hb) (fun j => x (Sum.inl j))) i
  | inr i =>
    exact congrFun (foldReducedDZeroDOne31 s (point hb) (fun j => x (Sum.inr j))) i

def pointHighTailMask31 (n : ℤ) : PointParityRows31 hb → Prop
  | Sum.inl i => n ≤ 0 ∧ n%2=0 ∧ 1-n ≤ len I i.val
  | Sum.inr i => n ≤ 0 ∧ n%2≠0 ∧ 1-n ≤ len I i.val

def pointHighTailTerm31 (n : ℤ) : Submodule R (PointParityRows31 hb → R) where
  carrier := {x | ∀ i, ¬ pointHighTailMask31 hb n i → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    change x i+y i = 0
    rw [hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro a x hx i hi
    change a*x i=0
    rw [hx i hi, mul_zero]

private theorem pointHighTailD31_mem (n : ℤ)
    (x : PointParityRows31 hb → R) (hx : x ∈ pointHighTailTerm31 (R:=R) hb n)
    (hn : n+1 ≤ 0) :
    pointParityD31 s hb x ∈ pointHighTailTerm31 (R:=R) hb (n+1) := by
  have hn' : n ≤ 0 := by omega
  intro z hz
  cases z with
  | inl i =>
    change foldReducedDOne31 s (point hb) (fun j => x (Sum.inr j)) i = 0
    by_cases h : (n+1)%2=0
    · have hl : len I i.val < 1-(n+1) := by
        by_contra hh
        exact hz ⟨hn,h,by omega⟩
      have hu : foldPointReducedHigh31 hb (-1) (1-n) (fun j => x (Sum.inr j)) := by
        intro j hj
        exact hx (Sum.inr j) (fun hmask => (not_le_of_gt hj) hmask.2.2)
      exact foldPointReducedHigh31_d₁ s hb (1-n) _ hu i (by omega)
    · have he : n%2=0 := by omega
      have hx0 : (fun j : Fold.Row (point hb) (-1) => x (Sum.inr j)) = 0 := by
        funext j
        exact hx (Sum.inr j) (fun hmask => hmask.2.1 he)
      rw [hx0, map_zero, Pi.zero_apply]
  | inr i =>
    change foldReducedDZero31 s (point hb) (fun j => x (Sum.inl j)) i = 0
    by_cases h : (n+1)%2=0
    · have he : n%2≠0 := by omega
      have hx0 : (fun j : Fold.Row (point hb) 0 => x (Sum.inl j)) = 0 := by
        funext j
        exact hx (Sum.inl j) (fun hmask => he hmask.2.1)
      rw [hx0, map_zero, Pi.zero_apply]
    · have hl : len I i.val < 1-(n+1) := by
        by_contra hh
        exact hz ⟨hn,h,by omega⟩
      have hu : foldPointReducedHigh31 hb 0 (1-n) (fun j => x (Sum.inl j)) := by
        intro j hj
        exact hx (Sum.inl j) (fun hmask => (not_le_of_gt hj) hmask.2.2)
      exact foldPointReducedHigh31_d₀ s hb (1-n) _ hu i (by omega)

def pointHighTailD31 (n : ℤ) : pointHighTailTerm31 (R:=R) hb n →ₗ[R] pointHighTailTerm31 (R:=R) hb (n+1) :=
  if h : n+1 ≤ 0 then
    ((pointParityD31 s hb).domRestrict _).codRestrict _ (fun x => pointHighTailD31_mem s hb n x.val x.property h)
  else 0

theorem pointHighTailD31_square (n : ℤ) (x : pointHighTailTerm31 (R:=R) hb n) :
    pointHighTailD31 s hb (n+1) (pointHighTailD31 s hb n x) = 0 := by
  by_cases h₁ : n+1+1 ≤ 0
  · have h₀ : n+1 ≤ 0 := by omega
    rw [pointHighTailD31, dif_pos h₁, pointHighTailD31, dif_pos h₀]
    exact Subtype.ext (pointParityD31_square s hb x.val)
  · rw [pointHighTailD31, dif_neg h₁, LinearMap.zero_apply]


#print axioms pointParityD31_square
#print axioms pointHighTailD31_square
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
