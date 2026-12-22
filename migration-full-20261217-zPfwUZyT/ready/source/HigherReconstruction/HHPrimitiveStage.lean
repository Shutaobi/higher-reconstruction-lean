import HigherReconstruction.HHPrimitiveSigns
import HigherReconstruction.HHPrimitiveEnveloping

/-!
# §4.4–4.5: a concrete primitive and a strict Postnikov lift

This assembly starts from the given lower map and the unit/grade/bar
identities. It constructs a normalized cochain from its actual projected
defect, solves for a compatible primitive, and feeds the resulting
correction to BarConcreteLifting. No primitive or HH-vanishing hypothesis
is supplied to the adic theorem below. The comparison on *simple*
enveloping modules and the high Ext bound remain explicit.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarStageRestriction
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.BarConcreteLifting
  HigherReconstruction.HHBarMap HigherReconstruction.Spine.Coefficients

universe u
variable {k R A B : Type u} [Field k] [Ring R] [Algebra k R]
  {h : B → ℤ} {q p : ℤ} {M : Model k A R}

/-- Every array satisfying the pointwise degree and unit tests gives
an honest algebraic linear cochain on the direct sum of all words. -/
theorem pack (t : Arrays k A B) (top : ∀ w b, b ∈ (t w).support → h b = q)
    (norm : ∀ w, (M.u ∈ w ∨ degree M.g w ≠ -p) → t w = 0) :
    ∃ φ : cochains k (Top k h q) M.g M.u p, coords (M := M) φ = t := by
  let y : FreeMonoid A → Top k h q := fun w =>
    ⟨t (FreeMonoid.toList w), (Finsupp.mem_supported k _).mpr fun b hb => top _ b hb⟩
  let F : Words k A →ₗ[k] Top k h q := Finsupp.linearCombination k y
  have ev (w : List A) : out k h q (F (word w)) = t w := by
    change out k h q ((Finsupp.linearCombination k y) (Finsupp.single (FreeMonoid.ofList w) 1)) = t w
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  have hf : F ∈ cochains k (Top k h q) M.g M.u p := by
    apply mem_cochains.mpr
    intro w hw
    exact Subtype.ext ((ev w).trans (norm w hw))
  exact ⟨⟨F, hf⟩, funext ev⟩

/-- At total −q the coordinate array is in the exact correction domain;
the zero nullary coefficient follows from weight, not a convention. -/
def correction (φ : cochains k (Top k h q) M.g M.u (-q)) (deep : q ≤ -2) :
    Corrections k M.g h q M.u := by
  refine ⟨coords (M := M) φ, ?_, ?_, ?_⟩
  · unfold coords
    rw [empty_value (M := M) φ (by omega), map_zero]
  · intro w hw
    unfold coords
    rw [mem_cochains.mp φ.property w (.inl hw), map_zero]
  · intro w b hb
    by_contra ne
    have wt : h b = q := out_weight (φ.val (word w)) (Finsupp.mem_support_iff.mpr ne)
    have wrong : degree M.g w ≠ - -q := by omega
    unfold coords at ne
    rw [mem_cochains.mp φ.property w (.inr wrong), map_zero] at ne
    exact ne rfl

/-- Input equations for the concrete lower Postnikov diagram. -/
structure StageData (M : Model k A R) (h : B → ℤ) (q : ℤ)
    (ops' : Arrays k B B) (f : Arrays k A B) (u' : B) : Prop where
  deep : q ≤ -2
  nonpos' : ∀ b, h b ≤ -1
  bottom : ∀ b, q ≤ h b
  minimal : ∀ a, M.m [a] = 0
  unit' : UnitOps h u' ops'
  grade' : ∀ w, w ≠ [] → ∀ b ∈ (ops' w).support, h b = degree h w + 1
  square' : (insertionBar h ops').comp (insertionBar h ops') = 0
  gf : Graded M.g h f
  empty : f [] = 0
  strict : Strict M.u u' f
  compat : ∀ w, Retained M.g (q+1) w →
    barOnStage h (q+1) ops' (zeroLift h q f (word w)) =
      zeroLift h q f (barOnStage M.g (q+1) M.m (word w))

namespace StageData
variable {ops' : Arrays k B B} {f : Arrays k A B} {u' : B}
  (s : StageData M h q ops' f u')

include s in
theorem unit : UnitOps M.g M.u M.m :=
  ⟨M.unitGrade, s.minimal, M.unitLeft, M.unitRight, M.unitHigher⟩

include s in
theorem trunc_grade : Graded M.g h (truncateTaylor h (q+1) f) :=
  truncateTaylor_grade M.g h (q+1) f s.gf

variable {D : Actions k R (Top k h q)}
  (e : Ends M D (corestrict.comp (insertionBar h ops')) (truncateTaylor h (q+1) f))

include s e in
/-- Includes the unary unit, not covered by Normalized alone. -/
theorem actual_cocycle :
    ∃ z : cochains k (Top k h q) M.g M.u (-q+1),
      coords (M := M) z = obstruction M.g h q M.m ops' f ∧ d M D (-q+1) z = 0 := by
  obtain ⟨norm, closed⟩ := obstruction_normalized_cocycle M.g h q M.u M.m ops' f
    u' s.deep M.nonpos s.nonpos' s.bottom s.unit s.unit' M.grade s.grade' M.square s.square'
    s.gf s.strict.higher s.strict.unit s.compat
  have wt := obstruction_degree_one M.g h q M.m ops' f M.grade s.grade' s.gf
  have ok : ∀ w, (M.u ∈ w ∨ degree M.g w ≠ -(-q+1)) →
      obstruction M.g h q M.m ops' f w = 0 := by
    intro w hw
    by_cases nu : M.u ∈ w ∧ 2 ≤ w.length
    · exact norm w nu.1 nu.2
    have wrong : degree M.g w ≠ -(-q+1) := by
      rcases hw with hw | hw
      · have pos := List.length_pos_of_mem hw
        have len : ¬2 ≤ w.length := fun h => nu ⟨hw,h⟩
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (show w.length = 1 by omega)
        have : M.u = a := List.mem_singleton.mp hw
        subst a
        have hd := s.deep
        simp only [degree, List.map_singleton, List.sum_singleton, M.unitGrade]
        omega
      · exact hw
    ext b
    by_contra ne
    have t := wt w b (Finsupp.mem_support_iff.mpr ne)
    omega
  obtain ⟨z,hz⟩ := pack (M := M) (p := -q+1) (q := q) (h := h)
    (obstruction M.g h q M.m ops' f) (fun w b hb => (wt w b hb).1) ok
  refine ⟨z, hz, coords_injective (M := M) ?_⟩
  rw [coords_zero, ← obstruction_sign e s.trunc_grade z s.deep, hz]
  exact closed

include s e in
/-- The primitive of the *positive* Hochschild obstruction is exactly a
primitive of the *negative* projected commutator after suspension. -/
def primitive_of_solution
    (φ : cochains k (Top k h q) M.g M.u (-q))
    (sol : coords (M := M) (d M D (-q) φ) = obstruction M.g h q M.m ops' f) :
    Primitives M.g h q M.u M.m ops' f :=
  primitiveOfBoundary M.g h q M.u M.m ops' f (correction (M := M) φ s.deep)
    ((correction_sign e s.trunc_grade φ s.deep).trans (congrArg Neg.neg sol))

include s e in
theorem primitive_of_exact
    (exactAt : ∀ z : cochains k (Top k h q) M.g M.u (-q+1), d M D (-q+1) z = 0 →
      ∃ φ, d M D (-q) φ = z) :
    Nonempty (Primitives M.g h q M.u M.m ops' f) := by
  obtain ⟨z, hz, hc⟩ := s.actual_cocycle e
  obtain ⟨φ, hφ⟩ := exactAt z hc
  exact ⟨s.primitive_of_solution e φ (by rw [hφ, hz])⟩

variable {C : Type u} [CommRing C] [Algebra k C]
  [Module (Env k R) (Top k h q)] [IsScalarTower k (Env k R) (Top k h q)]
  [Module C (Top k h q)] [IsScalarTower k C (Top k h q)]
  [SMulCommClass (Env k R) C (Top k h q)]
  (ends : Ends M (actions k R (Top k h q))
    (corestrict.comp (insertionBar h ops')) (truncateTaylor h (q+1) f))
  (I : Ideal C) [IsNoetherianRing C] [Module.Finite C (Top k h q)]
  [IsAdicComplete I C] [FiniteDimensional k (C ⧸ I)] (hI : I ≤ Ideal.jacobson ⊥)
  {J : Type*} {Ext : J → Type*}
  (cmp : (barDifferential M).SimpleComparison (-q) Ext)
  (bound : ∀ i, Subsingleton (Ext i))

include s ends hI cmp bound in
theorem adic_primitive : Nonempty (Primitives M.g h q M.u M.m ops' f) :=
  s.primitive_of_exact ends (bar_primitive M I hI cmp bound)

include s ends hI cmp bound in
theorem adic_lift :
    ∃ c : Arrays k A B, IsStrictLift M.g h q M.u M.m ops' f u' c ∧
      (expand c).comp (stage M.g q) = expand c ∧ Coal (expand c) ∧
      (barOnStage h q ops').comp (expand c) = (expand c).comp (barOnStage M.g q M.m) := by
  obtain ⟨t⟩ := s.adic_primitive ends I hI cmp bound
  have lift := primitive_yields_lift M.g h q M.u M.m ops' f u' s.deep M.nonpos s.nonpos'
    s.bottom s.unit s.unit' M.grade s.grade' s.gf s.empty s.strict.higher s.strict.unit s.compat t
  exact ⟨_, lift, strict_lift_descends M.g h q M.u M.m ops' f u' M.nonpos s.nonpos'
    s.bottom s.unit s.unit' M.grade s.grade' _ lift⟩

#print axioms pack
#print axioms correction
#print axioms actual_cocycle
#print axioms primitive_of_solution
#print axioms adic_primitive
#print axioms adic_lift
end StageData
end HigherReconstruction.HHPrimitive

