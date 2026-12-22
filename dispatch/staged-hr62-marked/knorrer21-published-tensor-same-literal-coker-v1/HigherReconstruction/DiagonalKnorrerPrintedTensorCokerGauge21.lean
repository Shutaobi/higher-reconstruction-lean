import HigherReconstruction.DiagonalKnorrerConvention
import HigherReconstruction.DiagonalBRTVMatrixReal

/-! The published block convention has the same literal odd-block
cokernel as signed Knörrer tensor. Its established matrix gauge changes
only the new odd part. The comparison is therefore the identity on the
actual even generators, not a stable isomorphism after adding modules. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Knorrer

open Matrix
open scoped BigOperators Classical
universe v
variable {A C : Type v} [CommRing A] [CommRing C] {f : A}

private theorem printed_square21 (y w : C) {s : Shape}
    (x : Matrix s.idx s.idx C) (e : x ∈ s.entries s C 1)
    {c : C} (h : x*x = c • (1 : Matrix s.idx s.idx C)) :
    printed y w s x * printed y w s x =
      (c+y*w) • (1 : Matrix (s.idx ⊕ s.idx) (s.idx ⊕ s.idx) C) := by
  have he := conjugate y w x e
  calc
    _ = (gauge s * block y w x * gauge s) *
        (gauge s * block y w x * gauge s) := by rw [he]
    _ = gauge s * block y w x * (gauge s * gauge s) * block y w x * gauge s := by
      simp only [Matrix.mul_assoc]
    _ = gauge s * (block y w x * block y w x) * gauge s := by
      rw [gauge_sq, Matrix.mul_one, Matrix.mul_assoc (gauge s) (block y w x) (block y w x)]
    _ = _ := by
      rw [block_square y w x h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, gauge_sq]

/-- The actual printed differential on the original doubled shape. -/
def printedTensorFactor21 (ρ : A →+* C) (y w : C) (Q : Factor A f) :
    Factor C (ρ f+y*w) where
  size := double Q.size
  D := printed y w Q.size (Q.D.map ρ)
  odd := printed_odd y w _ (grade_map ρ Q.odd)
  square := by
    rw [double_one]
    exact printed_square21 y w _ (grade_map ρ Q.odd) (square_map ρ Q)

private theorem printed_mul_gauge21 (y w : C) {s : Shape}
    (x : Matrix s.idx s.idx C) (e : x ∈ s.entries s C 1) :
    printed y w s x * gauge s = gauge s * block y w x := by
  rw [← conjugate y w x e,
    Matrix.mul_assoc (gauge s * block y w x) (gauge s) (gauge s),
    gauge_sq, Matrix.mul_one]

private theorem parity_mulVec_apply21 (s : Shape) (z : s.idx → C) (i : s.idx) :
    (parity s).mulVec z i = (if s.w i % 2 = 0 then -1 else 1) * z i := by
  change (∑ j, (parity s : Matrix s.idx s.idx C) i j * z j) = _
  calc
    _ = (parity s : Matrix s.idx s.idx C) i i * z i := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro j _ hji
        rw [parity, Matrix.diagonal_apply, if_neg (Ne.symm hji), zero_mul]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    _ = _ := by rw [parity, Matrix.diagonal_apply_eq]

private theorem gauge_mulVec_inl21 (s : Shape) (z : (s.idx ⊕ s.idx) → C) (i : s.idx) :
    (gauge s).mulVec z (.inl i) = z (.inl i) := by
  simp only [gauge, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
    add_zero, zero_add]

private theorem gauge_mulVec_inr21 (s : Shape) (z : (s.idx ⊕ s.idx) → C) (i : s.idx) :
    (gauge s).mulVec z (.inr i) =
      (if s.w i % 2 = 0 then -1 else 1) * z (.inr i) := by
  simp only [gauge, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add]
  exact parity_mulVec_apply21 s (z ∘ Sum.inr) i

theorem printedTensorGaugeFixedEven21 (s : Shape) (x : ↥((double s).part C 0)) :
    (gauge s).mulVec x.val = x.val := by
  funext i
  rcases i with i | i
  · exact gauge_mulVec_inl21 s x.val i
  · rw [gauge_mulVec_inr21]
    by_cases h : s.w i % 2 = 0
    · have hx : x.val (.inr i) = 0 := x.property (Sum.inr i) (by
        change 2 * ((0 + (s.w i+1)) / 2) ≠ 0 + (s.w i+1)
        omega)
      rw [hx, mul_zero]
    · rw [if_neg h, one_mul]

private def gaugeOdd21 (s : Shape) (x : ↥((double s).part C (-1))) :
    ↥((double s).part C (-1)) :=
  ⟨(gauge s).mulVec x.val, by
    intro i hi
    change (gauge s).mulVec x.val i = 0
    rcases i with i | i
    · rw [gauge_mulVec_inl21, x.property (Sum.inl i) hi]
    · rw [gauge_mulVec_inr21, x.property (Sum.inr i) hi, mul_zero]⟩

private theorem gaugeOdd_involutive21 (s : Shape) :
    Function.Involutive (gaugeOdd21 (C:=C) s) := by
  intro x
  apply Subtype.ext
  change (gauge s).mulVec ((gauge s).mulVec x.val) = x.val
  rw [Matrix.mulVec_mulVec, gauge_sq, Matrix.one_mulVec]

private theorem printedTensor_d1_gauge21 (ρ : A →+* C) (y w : C) (Q : Factor A f)
    (x : ↥((double Q.size).part C (-1))) :
    (printedTensorFactor21 ρ y w Q).d₁ (gaugeOdd21 Q.size x) = (tensor ρ y w Q).d₁ x := by
  apply Subtype.ext
  change (printed y w Q.size (Q.D.map ρ)).mulVec ((gauge Q.size).mulVec x.val) =
    (block y w (Q.D.map ρ)).mulVec x.val
  rw [Matrix.mulVec_mulVec, printed_mul_gauge21 y w _ (grade_map ρ Q.odd),
    ← Matrix.mulVec_mulVec]
  exact printedTensorGaugeFixedEven21 Q.size ((tensor ρ y w Q).d₁ x)

/-- Equality of submodules of the *same* even coordinate module. -/
theorem printedTensorCokerRange21 (ρ : A →+* C) (y w : C) (Q : Factor A f) :
    LinearMap.range (printedTensorFactor21 ρ y w Q).d₁ =
      LinearMap.range (tensor ρ y w Q).d₁ := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨gaugeOdd21 Q.size z, ?_⟩
    exact ((printedTensor_d1_gauge21 ρ y w Q (gaugeOdd21 Q.size z)).symm.trans
      (congrArg (printedTensorFactor21 ρ y w Q).d₁ (gaugeOdd_involutive21 Q.size z)))
  · rintro ⟨z,rfl⟩
    exact ⟨gaugeOdd21 Q.size z, printedTensor_d1_gauge21 ρ y w Q z⟩

def printedTensorCokerEquiv21 (ρ : A →+* C) (y w : C) (Q : Factor A f) :
    (tensor ρ y w Q).cok ≃ₗ[C] (printedTensorFactor21 ρ y w Q).cok := by
  let L := LinearMap.range (tensor ρ y w Q).d₁
  let M := LinearMap.range (printedTensorFactor21 ρ y w Q).d₁
  have h : M = L := printedTensorCokerRange21 ρ y w Q
  let i : (tensor ρ y w Q).cok →ₗ[C] (printedTensorFactor21 ρ y w Q).cok :=
    L.mapQ M LinearMap.id (by
      intro z hz
      change z ∈ M
      exact (le_of_eq h.symm) hz)
  let p : (printedTensorFactor21 ρ y w Q).cok →ₗ[C] (tensor ρ y w Q).cok :=
    M.mapQ L LinearMap.id (by
      intro z hz
      change z ∈ L
      exact (le_of_eq h) hz)
  exact LinearEquiv.ofLinear i p
    (by
      apply LinearMap.ext
      intro z
      obtain ⟨x,rfl⟩ := M.mkQ_surjective z
      rfl)
    (by
      apply LinearMap.ext
      intro z
      obtain ⟨x,rfl⟩ := L.mkQ_surjective z
      rfl)

theorem printedTensorCokerEquiv_mkQ21 (ρ : A →+* C) (y w : C) (Q : Factor A f)
    (x : ↥((double Q.size).part C 0)) :
    printedTensorCokerEquiv21 ρ y w Q ((LinearMap.range (tensor ρ y w Q).d₁).mkQ x) =
    (LinearMap.range (printedTensorFactor21 ρ y w Q).d₁).mkQ x := rfl

#print axioms printedTensorFactor21
#print axioms printedTensorGaugeFixedEven21
#print axioms printedTensorCokerRange21
#print axioms printedTensorCokerEquiv21
#print axioms printedTensorCokerEquiv_mkQ21

end HigherReconstruction.PointRecovery.Morita.Z2.Knorrer
end
