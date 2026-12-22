import HigherReconstruction.DiagonalBRTVEntryFormula

/-! Entrywise scalar change in the actual parity matrix shapes. The
integer-graded differential sign is preserved; the same finite
ordered word is evaluated on both sides. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe v w
variable {A : Type v} {B : Type w} [CommRing A] [CommRing B]

def coefficientMatrix21 {ι κ : Type*} (g : A →+* B) :
    Matrix ι κ A →+ Matrix ι κ B where
  toFun M i j := g (M i j)
  map_zero' := by ext i j; exact map_zero g
  map_add' X Y := by ext i j; exact map_add g _ _

theorem coefficientMatrix_apply21 {ι κ : Type*} (g : A →+* B)
    (M : Matrix ι κ A) (i : ι) (j : κ) :
    coefficientMatrix21 g M i j = g (M i j) := rfl

theorem coefficientMatrix_mul21 {ι κ ν : Type*} [Fintype κ]
    (g : A →+* B) (X : Matrix ι κ A) (Y : Matrix κ ν A) :
    coefficientMatrix21 g (X * Y) = coefficientMatrix21 g X * coefficientMatrix21 g Y := by
  ext i j
  simp only [coefficientMatrix_apply21, Matrix.mul_apply, map_sum, map_mul]

theorem coefficientMatrix_one21 {ι : Type*} [DecidableEq ι] (g : A →+* B) :
    coefficientMatrix21 g (1 : Matrix ι ι A) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [coefficientMatrix_apply21, Matrix.one_apply, h]

theorem coefficientMatrix_smul21 {ι κ : Type*} (g : A →+* B) (a : A)
    (X : Matrix ι κ A) :
    coefficientMatrix21 g (a • X) = g a • coefficientMatrix21 g X := by
  ext i j
  exact map_mul g a (X i j)

theorem coefficientMatrix_twist21 {ι κ : Type*} (g : A →+* B) (n : ℤ)
    (X : Matrix ι κ A) :
    coefficientMatrix21 g (twist n X) = twist n (coefficientMatrix21 g X) :=
  twist_map (coefficientMatrix21 g) n X

theorem coefficientMatrix_prod21 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : A →+* B) (xs : List (Matrix ι ι A)) :
    coefficientMatrix21 g xs.prod = (xs.map (coefficientMatrix21 g)).prod := by
  induction xs with
  | nil => exact coefficientMatrix_one21 g
  | cons x xs ih =>
    simp only [List.prod_cons, List.map_cons, coefficientMatrix_mul21, ih]

theorem coefficientCorrectedRow21 {ι : Type*} [Fintype ι]
    (g : A →+* B) (c : ι → A) (i : Matrix ι ι A) (uθ : ι → Matrix ι ι A) :
    coefficientMatrix21 g (i - ∑ j, c j • uθ j) =
      coefficientMatrix21 g i - ∑ j, g (c j) • coefficientMatrix21 g (uθ j) := by
  rw [map_sub, map_sum]
  simp only [coefficientMatrix_smul21]

theorem coefficientMatrix_grade21 (g : A →+* B) (s t : Shape) (n : ℤ)
    {M : Matrix t.idx s.idx A} (h : M ∈ s.entries t A n) :
    coefficientMatrix21 g M ∈ s.entries t B n := by
  intro a b hParity
  exact (congrArg g (h a b hParity)).trans (map_zero g)

def coefficientFactor21 (g : A →+* B) {f : A} (q : Factor A f) : Factor B (g f) := by
  classical
  refine ⟨q.size, coefficientMatrix21 g q.D,
    coefficientMatrix_grade21 g q.size q.size 1 q.odd, ?_⟩
  rw [← coefficientMatrix_mul21, q.square, coefficientMatrix_smul21, coefficientMatrix_one21]

def coefficientLabel21 (g : A →+* B) {f : A} (q : Label f) : Label (g f) :=
  ULift.up (coefficientFactor21 g q.down)

theorem coefficientLabel_D21 (g : A →+* B) {f : A} (q : Label f) :
    (coefficientLabel21 g q).down.D = coefficientMatrix21 g q.down.D := rfl

#print axioms coefficientMatrix_mul21
#print axioms coefficientMatrix_prod21
#print axioms coefficientCorrectedRow21
#print axioms coefficientFactor21
#print axioms coefficientLabel_D21
end HigherReconstruction.PointRecovery.Morita.Z2
end
