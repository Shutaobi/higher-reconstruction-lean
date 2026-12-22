import HigherReconstruction.DiagonalSection31DROriginalOddRelativeGaugeCoalgebra31
import HigherReconstruction.DiagonalSection31DROriginalOddRelativeGaugeNilpotence31
import HigherReconstruction.DiagonalSection31DROriginalOddBarHalfPrefix31
import HigherReconstruction.ContactBarCoderivationLog

/-! A single common finite cut for the actual relative gauge on an
original bar word sum and its actual deconcatenation. The half power
squares to that gauge on the very same input. There is no assertion of
a uniform cut for the whole bar complex. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarMarked
open HigherReconstruction.ContactFormal.BarLog
open Polynomial Finset
open scoped TensorProduct

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I) (f : Arrays P) (hf : GaugeData P f)

theorem actualOddRelativeHalfCoalCommonCut31 (x : W P) :
    let N : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
    ∃ q : ℕ, ∀ r ≥ q,
      (∀ i : ℕ, r < i → (N^i) x = 0) ∧
      (pathAt N r (2:k)⁻¹ (pathAt N r (2:k)⁻¹ x) = actualOddRelativeGauge31 P f hf x) ∧
      (∀ t : k, deconcat (pathAt N r t x) =
        TensorProduct.map (pathAt N r t) (pathAt N r t) (deconcat x)) := by
  let g : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap
  let N : Module.End k (W P) := g - 1
  let Δ : W P →ₗ[k] W P ⊗[k] W P := deconcat
  change ∃ q : ℕ, ∀ r ≥ q,
    (∀ i : ℕ, r < i → (N^i) x = 0) ∧
    (pathAt N r (2:k)⁻¹ (pathAt N r (2:k)⁻¹ x) = g x) ∧
    (∀ t : k, Δ (pathAt N r t x) =
      TensorProduct.map (pathAt N r t) (pathAt N r t) (Δ x))
  have nil : LocallyNilpotent N := actualOddRelativeGaugeDeviationNilpotent31 P f hf
  have hOne : (1+N : Module.End k (W P)) = g := by
    change 1 + (g - 1) = g
    abel
  have hg : ∀ z, Δ ((1+N) z) = TensorProduct.map (1+N) (1+N) (Δ z) := by
    intro z
    rw [hOne]
    exact (actualOddRelativeGauge_coalgebra31 P f hf).apply z
  obtain ⟨q,hq⟩ := nil x
  obtain ⟨s,hs⟩ := path_tensor_nat_local N nil (Δ x)
  refine ⟨max q s, ?_⟩
  intro r hr
  have hkill (i : ℕ) (hi : r < i) : (N^i) x = 0 :=
    hq i (lt_of_le_of_lt ((le_max_left _ _).trans hr) hi)
  refine ⟨hkill, ?_, ?_⟩
  · exact (pathAt_half_same_bar_cut31 P N r x hkill).trans
      (congrArg (fun g' : Module.End k (W P) => g' x) hOne)
  · intro t
    let b := Module.Free.chooseBasis k (W P ⊗[k] W P)
    apply b.repr.injective
    ext i
    let l : W P ⊗[k] W P →ₗ[k] k := (Finsupp.lapply i).comp b.repr.toLinearMap
    let L : k[X] := ∑ i ∈ range (r+1), binomial k i * C (l (Δ ((N^i) x)))
    let R : k[X] := ∑ i ∈ range (r+1), ∑ j ∈ range (r+1),
      (binomial k i * binomial k j) * C (l (TensorProduct.map (N^i) (N^j) (Δ x)))
    have hL (u : k) : L.eval u = l (Δ (pathAt N r u x)) := by
      simp [L,pathAt,eval_finset_sum,LinearMap.sum_apply]
    have hR (u : k) : R.eval u = l (TensorProduct.map (pathAt N r u) (pathAt N r u) (Δ x)) := by
      rw [map_pathAt]
      simp [R,eval_finset_sum]
    have hEq : L = R := by
      apply sub_eq_zero.mp
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=k))).mono
      rintro u ⟨m,rfl⟩
      rw [Set.mem_setOf_eq,Polynomial.IsRoot.def,eval_sub,hL,hR,
        path_nat_local N r m x hkill,hs r ((le_max_right _ _).trans hr) m,
        natural_coalgebra_powers Δ (1+N) hg,sub_self]
    change l (Δ (pathAt N r t x)) = l (TensorProduct.map (pathAt N r t) (pathAt N r t) (Δ x))
    exact (hL t).symm.trans ((congrArg (fun p : k[X] => p.eval t) hEq).trans (hR t))

#print axioms actualOddRelativeHalfCoalCommonCut31
end HigherReconstruction.OddRoof.Taylor.Prism
end
