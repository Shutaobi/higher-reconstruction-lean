import HigherReconstruction.PaperJoins.Sec081D5OriginalFreeSlice
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Coefficients on three literal returns of the single CovariantZero map.
No total grading or geometric faithfulness is assumed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
open GenericDoubleRoot Singular Weyl Cech Moment Moment.Transfer
open scoped TensorProduct BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
universe u
variable {K : Type u} [Field K]
local instance degreeTestCartan22 : Algebra (Cartan K) K := (zeroCartan K).toAlgebra
private abbrev physicalEnd22 (a ii : K) :=
  Module.End (invariants (binRot a) (binRef K))
    (covModule (binRot a) (binRef K) (MvPolynomial.C a) (MvPolynomial.C ii))
local instance degreeTestRing22 (a ii : K) : Ring (physicalEnd22 a ii) :=
  Module.End.instRing (R := invariants (binRot a) (binRef K))
    (N₁ := covModule (binRot a) (binRef K) (MvPolynomial.C a) (MvPolynomial.C ii))
local instance degreeTestScalar22 (a ii : K) : Algebra K (physicalEnd22 a ii) :=
  invMatK (binRot a) (binRef K) (MvPolynomial.C a) (MvPolynomial.C ii)
local instance degreeTestModule22 (a ii : K) : Module K (physicalEnd22 a ii) :=
  @Algebra.toModule K (physicalEnd22 a ii) _ _ (degreeTestScalar22 a ii)

/-- The two extending arrows, followed by the eight original finite arrows;
this merely indexes the ten reads of the existing map. -/
def originalTenLetter22 : Fin 10 → Sum Bool Moment.Edge
  | 0 => .inl false | 1 => .inl true | 2 => .inr .u₁ | 3 => .inr .v₁
  | 4 => .inr .u₂ | 5 => .inr .v₂ | 6 => .inr .plus | 7 => .inr .qplus
  | 8 => .inr .minus | _ => .inr .qminus

private def slots22 : Sum Bool Moment.Edge → Option Moment.V × Option Moment.V
  | .inl false => (none, some 1)
  | .inl true => (some 1, none)
  | .inr a => (some (Moment.src a), some (Moment.src (Moment.rev a)))

private theorem slotsTenInj22 : Function.Injective (slots22 ∘ originalTenLetter22) := by
  decide

variable {Γ : Type u} [Ring Γ] [Algebra (Cartan K) Γ]
  (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)

def originalLetterSection22 : Sum Bool Moment.Edge → Γ
  | .inl false => T.U
  | .inl true => T.Z
  | .inr a => T.X a

private theorem leftSlot22 (l : Sum Bool Moment.Edge) :
    T.E (slots22 l).1 * originalLetterSection22 T l = originalLetterSection22 T l := by
  rcases l with b | a
  · cases b
    · exact T.sourceU
    · exact T.sourceZ
  · exact T.source a

private theorem rightSlot22 (l : Sum Bool Moment.Edge) :
    originalLetterSection22 T l * T.E (slots22 l).2 = originalLetterSection22 T l := by
  rcases l with b | a
  · cases b
    · exact T.targetU
    · exact T.targetZ
  · exact T.target a

/-- Isolate a coefficient by its two literal idempotents. No graded-dimension
or injectivity assertion is an input. -/
private theorem independentEntries22 {k A I J : Type*} [Field k] [Ring A] [Algebra k A]
    [DecidableEq J] (e : J → A) (v : I → A) (ij : I → J × J)
    (orth : ∀ l r, e l * e r = if l = r then e l else 0)
    (left : ∀ i, e (ij i).1 * v i = v i) (right : ∀ i, v i * e (ij i).2 = v i)
    (ind : Function.Injective ij) (nz : ∀ i, v i ≠ 0) : LinearIndependent k v := by
  classical
  apply linearIndependent_iff'.2
  intro s g hz i hi
  have off (j : I) (ne : j ≠ i) : e (ij i).1 * v j * e (ij i).2 = 0 := by
    by_cases h : (ij i).1 = (ij j).1
    · have hr : (ij j).2 ≠ (ij i).2 := fun q => ne (ind (Prod.ext h.symm q))
      calc
        _ = e (ij i).1 * ((v j * e (ij j).2) * e (ij i).2) := by rw [right j, mul_assoc]
        _ = 0 := by rw [mul_assoc (v j), orth, if_neg hr, mul_zero, mul_zero]
    · have hx : e (ij i).1 * v j = 0 := calc
        _ = e (ij i).1 * (e (ij j).1 * v j) := congrArg (fun t : A => e (ij i).1 * t) (left j).symm
        _ = 0 := by rw [← mul_assoc, orth, if_neg h, zero_mul]
      rw [hx, zero_mul]
  have zz : g i • v i = 0 := calc
    _ = ∑ j ∈ s, g j • (e (ij i).1 * v j * e (ij i).2) := by
      rw [Finset.sum_eq_single i]
      · rw [left i, right i]
      · intro j _ hj
        rw [off j hj, smul_zero]
      · intro hn
        exact (hn hi).elim
    _ = e (ij i).1 * (∑ j ∈ s, g j • v j) * e (ij i).2 := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    _ = 0 := by rw [hz, mul_zero, zero_mul]
  exact (smul_eq_zero.mp zz).resolve_right (nz i)

/-- Apply to φ.toRingHom and the last three conjuncts of the *same*
`polynomialCovariantPhi` witness. hE is not even needed for nonvanishing:
the edge supports force each physical vertex image to be nonzero. -/
theorem originalPhysicalTenDegreeOne22 [CharZero K] (a ii : K) (hii : ii ^ 2 = -1)
    (φ : K ⊗[Cartan K] Γ →+* physicalEnd22 a ii)
    (hX : ∀ j w, ((φ ((1 : K) ⊗ₜ[Cartan K] T.X j)) w).val =
      arrow (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.C ii) j w.val)
    (hU : ∀ w, ((φ ((1 : K) ⊗ₜ[Cartan K] T.U)) w).val =
      UU (MvPolynomial.X 0) (MvPolynomial.X 1) w.val)
    (hZ : ∀ w, ((φ ((1 : K) ⊗ₜ[Cartan K] T.Z)) w).val =
      ZZ (MvPolynomial.X 0) (MvPolynomial.X 1) w.val) :
    (∀ i, φ ((1 : K) ⊗ₜ[Cartan K] T.E i) ≠ 0) ∧
    (∀ l, φ ((1 : K) ⊗ₜ[Cartan K] originalLetterSection22 T l) ≠ 0) ∧
    LinearIndependent K (fun i : Fin 10 =>
      φ ((1 : K) ⊗ₜ[Cartan K] originalLetterSection22 T (originalTenLetter22 i))) := by
  let p : Γ →+* physicalEnd22 a ii :=
    φ.comp (Algebra.TensorProduct.includeRight : Γ →ₐ[Cartan K] K ⊗[Cartan K] Γ).toRingHom
  let A := fun j => p (T.X j)
  let U := p T.U
  let Z := p T.Z
  let w := freeIn22 (binRot a) (binRef K) (MvPolynomial.C a) (MvPolynomial.C ii) 1
  have wf : w.val .free = (1 : Cover K) := rfl
  have ax (j) (y) : (A j y).val = arrow (MvPolynomial.X 0) (MvPolynomial.X 1)
      (MvPolynomial.C ii) j y.val := hX j y
  have au (y) : (U y).val = UU (MvPolynomial.X 0) (MvPolynomial.X 1) y.val := hU y
  have az (y) : (Z y).val = ZZ (MvPolynomial.X 0) (MvPolynomial.X 1) y.val := hZ y
  let read := fun (pt : Fin 2 → K) (F : physicalEnd22 a ii) =>
    MvPolynomial.eval pt ((F w).val .free)
  have read0 (pt : Fin 2 → K) : read pt 0 = 0 := by
    change MvPolynomial.eval pt (0 : Cover K) = 0
    exact map_zero _
  have eL : read (fun _ => 1) (U * A .v₁ * A .u₁ * Z) = 4 := by
    change MvPolynomial.eval _ ((U (A .v₁ (A .u₁ (Z w)))).val .free) = 4
    simp only [au, ax, az]
    norm_num [UU, ZZ, arrow, smul_eq_mul, wf]
  let pt : Fin 2 → K := fun j => if j = 0 then 1 else 0
  have eP : read pt (U * A .u₂ * A .plus * A .qplus * A .v₂ * Z) = -(2 * ii) := by
    change MvPolynomial.eval pt ((U (A .u₂ (A .plus (A .qplus (A .v₂ (Z w)))))).val .free) = _
    simp only [au, ax, az]
    norm_num [UU, ZZ, arrow, smul_eq_mul, wf, pt]
  have eM : read pt (U * A .u₂ * A .minus * A .qminus * A .v₂ * Z) = 2 * ii := by
    change MvPolynomial.eval pt ((U (A .u₂ (A .minus (A .qminus (A .v₂ (Z w)))))).val .free) = _
    simp only [au, ax, az]
    norm_num [UU, ZZ, arrow, smul_eq_mul, wf, pt]
  have ni : ii ≠ 0 := by rintro rfl; norm_num at hii
  have nL : U * A .v₁ * A .u₁ * Z ≠ 0 := by
    intro h
    rw [h, read0] at eL
    norm_num at eL
  have nP : U * A .u₂ * A .plus * A .qplus * A .v₂ * Z ≠ 0 := by
    intro h
    rw [h, read0] at eP
    exact (neg_ne_zero.mpr (mul_ne_zero (by norm_num) ni)) eP.symm
  have nM : U * A .u₂ * A .minus * A .qminus * A .v₂ * Z ≠ 0 := by
    intro h
    rw [h, read0] at eM
    exact (mul_ne_zero (by norm_num) ni) eM.symm
  have every (l : Sum Bool Moment.Edge) : p (originalLetterSection22 T l) ≠ 0 := by
    rcases l with b | j
    · cases b
      · change U ≠ 0
        intro h; exact nL (by simp [h])
      · change Z ≠ 0
        intro h; exact nL (by simp [h])
    · change A j ≠ 0
      intro h
      cases j <;> first
        | exact nL (by simp only [h, zero_mul, mul_zero])
        | exact nP (by simp only [h, zero_mul, mul_zero])
        | exact nM (by simp only [h, zero_mul, mul_zero])
  have left (l) : p (T.E (slots22 l).1) * p (originalLetterSection22 T l) =
      p (originalLetterSection22 T l) :=
    (p.map_mul _ _).symm.trans (congrArg p (leftSlot22 T l))
  have right (l) : p (originalLetterSection22 T l) * p (T.E (slots22 l).2) =
      p (originalLetterSection22 T l) :=
    (p.map_mul _ _).symm.trans (congrArg p (rightSlot22 T l))
  refine ⟨?_, every, ?_⟩
  · intro i hi
    obtain ⟨l, hl⟩ : ∃ l : Sum Bool Moment.Edge, (slots22 l).1 = i := by
      rcases i with _ | j
      · exact ⟨.inl false, rfl⟩
      · fin_cases j
        · exact ⟨.inr .u₁, rfl⟩
        · exact ⟨.inr .u₂, rfl⟩
        · exact ⟨.inr .plus, rfl⟩
        · exact ⟨.inr .qplus, rfl⟩
        · exact ⟨.inr .qminus, rfl⟩
    change p (T.E i) = 0 at hi
    have hlz := left l
    rw [hl, hi, zero_mul] at hlz
    exact every l hlz.symm
  · refine independentEntries22 (k:=K) (A:=physicalEnd22 a ii)
      (I:=Fin 10) (J:=Option Moment.V) (fun i => p (T.E i))
      (fun i => p (originalLetterSection22 T (originalTenLetter22 i)))
      (slots22 ∘ originalTenLetter22) ?_
      (fun i => left (originalTenLetter22 i))
      (fun i => right (originalTenLetter22 i))
      slotsTenInj22 (fun i => every (originalTenLetter22 i))
    intro l r
    rw [← p.map_mul, T.ortho]
    by_cases eq : l = r <;> simp [eq]

#print axioms originalPhysicalTenDegreeOne22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.BinEval22
end
