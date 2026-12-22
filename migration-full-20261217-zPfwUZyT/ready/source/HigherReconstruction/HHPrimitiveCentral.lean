import HigherReconstruction.HHPrimitiveComparison

/-!
# §4: reduction to the manuscript's central-base and left-finite inputs

The central C-action used for the adic filtration is the restriction
along C → R → R ⊗ₖ Rᵒᵖ on the LEFT. It commutes with the entire
enveloping action, irrespective of the other C-action. The two binary
action identities are asked only on actual H⁰ basis vectors and use
the unsuspended product determined by the given target bar, before
truncation.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u v
variable {k R A B G C V : Type u} [Field k] [Ring R] [Algebra k R]
  [CommRing C] [Algebra k C] [Algebra C R] [IsScalarTower k C R]
  [AddCommGroup V] [Module k V] [Module (Env k R) V] [IsScalarTower k (Env k R) V]

/-- The actual left R-action induced by the enveloping algebra. -/
def leftModule (k R V : Type u) [Field k] [Ring R] [Algebra k R] [AddCommGroup V]
    [Module (Env k R) V] : Module R V :=
  Module.compHom V (leftIncl k R).toRingHom

/-- The action used throughout is the left action alone. -/
def leftCentral (k R C V : Type u) [Field k] [Ring R] [Algebra k R]
    [CommRing C] [Algebra k C] [Algebra C R] [IsScalarTower k C R]
    [AddCommGroup V] [Module (Env k R) V] : Module C V :=
  Module.compHom V (algebraMap C (Env k R))

theorem left_tower (k R C V : Type u) [Field k] [Ring R] [Algebra k R]
    [CommRing C] [Algebra k C] [Algebra C R] [IsScalarTower k C R]
    [AddCommGroup V] [Module (Env k R) V] :
    letI := leftModule k R V
    letI := leftCentral k R C V
    IsScalarTower C R V := by
  letI := leftModule k R V
  letI := leftCentral k R C V
  exact IsScalarTower.of_algebraMap_smul fun _ _ => rfl

theorem left_field_tower (k R C V : Type u) [Field k] [Ring R] [Algebra k R]
    [CommRing C] [Algebra k C] [Algebra C R] [IsScalarTower k C R]
    [AddCommGroup V] [Module k V] [Module (Env k R) V] [IsScalarTower k (Env k R) V] :
    letI := leftCentral k R C V
    IsScalarTower k C V := by
  letI := leftCentral k R C V
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  change (leftIncl k R (algebraMap C R (algebraMap k C c))) • x = c • x
  rw [← IsScalarTower.algebraMap_apply k C R, AlgHom.commutes, IsScalarTower.algebraMap_smul]

theorem central_commutes (k R C V : Type u) [Field k] [Ring R] [Algebra k R]
    [CommRing C] [Algebra k C] [Algebra C R] [IsScalarTower k C R]
    [AddCommGroup V] [Module (Env k R) V] :
    letI := leftCentral k R C V
    SMulCommClass (Env k R) C V := by
  letI := leftCentral k R C V
  constructor
  intro a c v
  change a • ((algebraMap C (Env k R) c) • v) = algebraMap C (Env k R) c • (a • v)
  rw [← mul_smul, ← mul_smul, Algebra.commutes]

theorem central_finite (k R C V : Type u) [Field k] [Ring R] [Algebra k R]
    [CommRing C] [Algebra k C] [Algebra C R] [IsScalarTower k C R]
    [AddCommGroup V] [Module (Env k R) V] [Module.Finite C R]
    (finite : letI := leftModule k R V; Module.Finite R V) :
    letI := leftCentral k R C V
    Module.Finite C V := by
  letI := leftModule k R V
  letI := leftCentral k R C V
  letI := left_tower k R C V
  letI : Module.Finite R V := finite
  exact Module.Finite.trans R V

/-- Do not impose a second, independent action on the coefficient:
the witness is the action via the left copy of R. -/
theorem central_data (k R C V : Type u) [Field k] [Ring R] [Algebra k R]
    [CommRing C] [Algebra k C] [Algebra C R] [IsScalarTower k C R]
    [AddCommGroup V] [Module k V] [Module (Env k R) V] [IsScalarTower k (Env k R) V]
    [Module.Finite C R] (finite : letI := leftModule k R V; Module.Finite R V) :
    ∃ m : Module C V, letI := m
                      IsScalarTower k C V ∧ SMulCommClass (Env k R) C V ∧
                      Module.Finite C V ∧ IsScalarTower C (Env k R) V := by
  refine ⟨leftCentral k R C V, left_field_tower k R C V, central_commutes k R C V,
    central_finite k R C V finite, ?_⟩
  exact IsScalarTower.of_compHom (R := C) (A := Env k R) (M := V)

theorem finite_residue (k C : Type u) [Field k] [CommRing C] [Algebra k C]
    (I : Ideal C) (residue : Function.Surjective (algebraMap k (C ⧸ I))) :
    FiniteDimensional k (C ⧸ I) :=
  Module.Finite.of_surjective (Algebra.linearMap k (C ⧸ I)) residue

section Binary
variable {h : B → ℤ} {q : ℤ} {ops' : Arrays k B B} {f : Arrays k A B}
  {M : Model k A R} {u' : B}

def binaryProduct (h : B → ℤ) (P : Words k B →ₗ[k] Letters k B) :
    Letters k B →ₗ[k] Letters k B →ₗ[k] Letters k B :=
  ((LinearMap.mul k (Words k B)).compl₁₂ (letter.comp (parityLetter h)) letter).compr₂
    P

abbrev targetPair (h : B → ℤ) (ops' : Arrays k B B) :=
  binaryProduct h (corestrict.comp (insertionBar h ops'))

set_option maxHeartbeats 800000 in
theorem pair_sign (P : Words k B →ₗ[k] Letters k B) (a b : B) :
    P (word [a,b]) =
      koszulSign k (h a) • binaryProduct h P (Finsupp.single a 1) (Finsupp.single b 1) := by
  have hom : ∀ c ∈ (Finsupp.single a (1:k)).support, h c = h a := fun c hc =>
    congrArg h ((Finsupp.mem_support_single c a (1:k)).mp hc).1
  change P (word [a,b]) = koszulSign k (h a) •
    P (letter (parityLetter h (Finsupp.single a 1)) * letter (Finsupp.single b 1))
  rw [parityLetter_grade h (h a) _ hom, map_smul, letter_single, letter_single, one_smul,
    one_smul, smul_mul_assoc, map_smul, sign_smul_involutive, ← word_append]
  rfl

theorem degreeZero_apply (h : B → ℤ) (x : Letters k B) (a : B) :
    degreeZero h x a = if h a = -1 then x a else 0 := by
  classical
  change (x.filter (fun b => decide (h b = -1) = true)) a = _
  rw [Finsupp.filter_apply]
  simp

theorem projected_unary (deep : q ≤ -2) (gf : Graded M.g h f) (a : A) :
    degreeZero h (truncateTaylor h (q+1) f [a]) =
      if M.g a = -1 then f [a] else 0 := by
  ext b
  rw [degreeZero_apply,truncateTaylor,letterCut_apply]
  by_cases hb : b ∈ (f [a]).support
  · have wt := gf [a] (by simp) b hb
    simp [degree] at wt
    split_ifs <;> simp_all
    omega
  · split_ifs <;> simp [Finsupp.notMem_support_iff.mp hb]

variable [Module (Env k R) (Top k h q)] [IsScalarTower k (Env k R) (Top k h q)]

/-- Agreement of the supplied bimodule structure with multiplication
by the actual unary H⁰ image, without any shifted signs in the input. -/
structure PulledActions (M : Model k A R) (ops' : Arrays k B B) (f : Arrays k A B) : Prop where
  left : ∀ a, M.g a = -1 → ∀ x : Top k h q,
    targetPair h ops' (f [a]) (out k h q x) =
      out k h q ((actions k R (Top k h q)).left (M.proj (Finsupp.single a 1)) x)
  right : ∀ a, M.g a = -1 → ∀ x : Top k h q,
    targetPair h ops' (out k h q x) (f [a]) =
      out k h q ((actions k R (Top k h q)).right (M.proj (Finsupp.single a 1)) x)

theorem pulled_ends (s : StageData M h q ops' f u')
    (a₀ : PulledActions (h := h) (q := q) M ops' f) :
    Ends M (actions k R (Top k h q))
      (corestrict.comp (insertionBar h ops')) (truncateTaylor h (q+1) f) := by
  apply ends_of_binary _ _ _ _ (targetPair h ops') (pair_sign _)
  · intro a x
    rw [projected_unary (M := M) s.deep s.gf]
    by_cases ha : M.g a = -1
    · rw [if_pos ha, a₀.left a ha]
    · rw [if_neg ha, M.projGrade a ha]
      simp
  · intro a x
    rw [projected_unary (M := M) s.deep s.gf]
    by_cases ha : M.g a = -1
    · rw [if_pos ha, a₀.right a ha]
    · rw [if_neg ha, M.projGrade a ha]
      simp

end Binary

namespace StageData
variable {h : B → ℤ} {q : ℤ} {ops' : Arrays k B B} {f : Arrays k A B}
  {M : Model k A R} {N : Model k G R} {u' : B}
  [Module (Env k R) (Top k h q)] [IsScalarTower k (Env k R) (Top k h q)]
  {Ext : Pair k R → ℤ → Type v}

set_option maxHeartbeats 250000 in
/-- Manuscript specialization: only finiteness on the left over R is
required. The left-C adic module structure and all tower/commutation
proofs are constructed, as is the exact H⁰ endpoint reduction. -/
theorem central_lift (s : StageData M h q ops' f u')
    (a₀ : PulledActions (h := h) (q := q) M ops' f)
    (C : Type u) [CommRing C] [Algebra k C] [Algebra C R] [IsScalarTower k C R]
    [IsNoetherianRing C] [Module.Finite C R] (I : Ideal C)
    [IsAdicComplete I C] (hI : I ≤ Ideal.jacobson ⊥)
    (residue : Function.Surjective (algebraMap k (C ⧸ I)))
    (finite : letI := leftModule k R (Top k h q); Module.Finite R (Top k h q))
    (eig : EigenInput k) (t : Transition M N)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (resolution : QResolution N Ext (-q))
    (cutoff : ℤ) (above : cutoff < -q+1)
    (bound : ∀ i r, cutoff < r → Subsingleton (Ext i r)) :
    ∃ c : Arrays k A B, IsStrictLift M.g h q M.u M.m ops' f u' c ∧
      (expand c).comp (stage M.g q) = expand c ∧ Coal (expand c) ∧
      (barOnStage h q ops').comp (expand c) = (expand c).comp (barOnStage M.g q M.m) := by
  obtain ⟨m, tk, tc, fm, _⟩ := central_data k R C (Top k h q) finite
  letI := finite_residue k C I residue
  exact s.lift_from_Q (pulled_ends s a₀) I hI
    eig t qi resolution cutoff above bound

#print axioms central_data
#print axioms finite_residue
#print axioms central_finite
#print axioms central_commutes
#print axioms pair_sign
#print axioms projected_unary
#print axioms pulled_ends
#print axioms central_lift
end StageData
end HigherReconstruction.HHPrimitive

