import HigherReconstruction.CompletedReductionBase
import HigherReconstruction.CompletedMixedCoordinates

/-!
# Actual mixed diagonal reduction with all corrected weights

The exterior-symbol chain map is the recursively constructed
coefficientwise augmentation on the creation sector and paired cone
projection on every corrected-contraction sector. It is onto and its
kernel is acyclic, on the actual completed rings and actual F.
-/

namespace HigherReconstruction.CompletedMixedReduction

open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedReductionBase
open CompletedMixedCoordinates SpecializedDiagonalWeights FormalDiagonalHessian
open PairedExteriorReduction PairedFiniteReduction KoszulFiniteExtension KoszulHessian

noncomputable section

section Generic

variable {R T A A' B V W : Type*} [CommRing R] [CommRing T]
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup B] [Module T B] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module T W]

def replaceWeights {f : R →+* T} {a a' : Module.Dual R V} {b b' : Module.Dual T W}
    (q : Reduction f (contract a) (contract b)) (ha : a = a') (hb : b = b') :
    Reduction f (contract a') (contract b') := by
  subst a'
  subst b'
  exact q

def transportSource {f : R →+* T} {d : A →ₗ[R] A} {d' : A' →ₗ[R] A'} {e : B →ₗ[T] B}
    (q : Reduction f d e) (u : A' ≃ₗ[R] A) (chain : ∀ x, u (d' x) = d (u x)) :
    Reduction f d' e where
  proj := q.proj.comp u.toLinearMap.toAddMonoidHom
  scalar r x := by
    change q.proj (u (r • x)) = f r • q.proj (u x)
    rw [map_smul, q.scalar]
  chain x := by
    change q.proj (u (d' x)) = e (q.proj (u x))
    rw [chain, q.chain]
  onto := q.onto.comp u.surjective
  kernel_exact x hx hq := by
    have hz : d (u x) = 0 := by rw [← chain, hx, map_zero]
    obtain ⟨y, hy, hqy⟩ := q.kernel_exact (u x) hz hq
    refine ⟨u.symm y, ?_, ?_⟩
    · apply u.injective
      rw [chain, LinearEquiv.apply_symm_apply, hy]
    · change q.proj (u (u.symm y)) = 0
      rwa [LinearEquiv.apply_symm_apply]

end Generic

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

omit [CharZero k] in
theorem source_inverse_weight (F : P k I) :
    (sideWeight aDot (finiteRow F)).comp (srcEquiv (k := k) (I := I)).symm.toLinearMap =
      symbolWeight F := by
  rw [← source_equiv_weight]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

theorem target_inverse_weight (F : P k I) :
    (dot (fun j ↦ specialize (finiteRow F j))).comp (tgtEquiv (k := k) (I := I)).symm.toLinearMap =
      row (diagonalWeight F) := by
  rw [← target_equiv_weight]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- The source contraction uses both aTuple and the nonzero corrected
weights. The target is contraction by the actual specialized u(F,Fᵢ). -/
def mixedReduction (F : P k I) :
    Reduction (specialize (k := k) (I := I)) (contract (symbolWeight F))
      (contract (row (diagonalWeight F))) :=
  replaceWeights
    (congr (appendFinite (baseReduction (k := k) (I := I)) _ (finiteRow F))
      (srcEquiv (k := k) (I := I)) (tgtEquiv (k := k) (I := I)))
    (source_inverse_weight F) (target_inverse_weight F)

def diagonalSymbol (F : P k I) :
    Ops (S k I) (SourceVectors k I) ≃ₗ[S k I] Ext (S k I) (Pair (S k I) (SourceVectors k I)) :=
  endSymbol period (corr (embedPotential F))

omit [CharZero k] in
theorem diagonalSymbol_chain (F : P k I) (x : Ops (S k I) (SourceVectors k I)) :
    diagonalSymbol F (delta (DDelta (embedPotential F)) x) =
      contract (symbolWeight F) (diagonalSymbol F x) :=
  formal_endSymbol_chain (embedPotential F) x

/-- Actual End(Δ) to the actual specialized u(F,Fᵢ)-Koszul complex.
The forward map is a semilinear chain map, not a claimed algebra map. -/
def endMixedReduction (F : P k I) :
    Reduction (specialize (k := k) (I := I)) (delta (DDelta (embedPotential F)))
      (contract (row (diagonalWeight F))) :=
  transportSource (mixedReduction F) (diagonalSymbol F) (diagonalSymbol_chain F)

theorem endMixedReduction_apply (F : P k I) (x : Ops (S k I) (SourceVectors k I)) :
    (endMixedReduction F).proj x = (mixedReduction F).proj (diagonalSymbol F x) := rfl

#print axioms mixedReduction
#print axioms diagonalSymbol_chain
#print axioms endMixedReduction
#print axioms endMixedReduction_apply

end

end HigherReconstruction.CompletedMixedReduction

