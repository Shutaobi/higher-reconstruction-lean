import HigherReconstruction.DiagonalSection31DROriginalOddHalfSignNat31
import HigherReconstruction.DiagonalSection31DROriginalOddRelativeGaugeNilpotence31
import HigherReconstruction.ContactBarCoderivationLog

/-! Uniqueness of the actual finite scalar polynomial gives the two
inverse laws for the original Laurent period-conjugate half-power.
The common cut works on x and its period flip; it is not a cut
uniform over all bar words. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.BarLog
open Polynomial Finset

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I) (f : Arrays P) (hf : GaugeData P f)

private theorem actualOddRelativePathSignInverseAt31 (r : ℕ) (x : W P)
    (hx : ∀ i : ℕ, r < i →
      (((actualOddRelativeGauge31 P f hf).toLinearMap - 1)^i) x = 0)
    (hsx : ∀ i : ℕ, r < i →
      (((actualOddRelativeGauge31 P f hf).toLinearMap - 1)^i) (actualOddPeriodFlip31 P x) = 0)
    (t : k) :
    let s := actualOddPeriodFlip31 P
    let N : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
    s (pathAt N r t (s (pathAt N r t x))) = x := by
  let s := actualOddPeriodFlip31 P
  let N : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
  change s (pathAt N r t (s (pathAt N r t x))) = x
  apply Finsupp.ext
  intro w
  let l : W P →ₗ[k] k := Finsupp.lapply w
  let L (i : ℕ) : W P →ₗ[k] k :=
    l.comp (s.toLinearMap.comp ((N^i).comp s.toLinearMap))
  have appL (i : ℕ) (y : W P) : L i y = l (s ((N^i) (s y))) := rfl
  let A : k[X] := ∑ i ∈ range (r+1), ∑ j ∈ range (r+1),
    (binomial k i * binomial k j) * C (L i ((N^j) x))
  have hA (u : k) : A.eval u = l (s (pathAt N r u (s (pathAt N r u x)))) := by
    let c (i : ℕ) : k := (binomial k i).eval u
    have form (y : W P) : pathAt N r u y =
        ∑ i ∈ range (r+1), c i • (N^i) y := by
      simp only [pathAt,LinearMap.sum_apply,LinearMap.smul_apply,c]
    calc
      _ = ∑ i ∈ range (r+1), ∑ j ∈ range (r+1), (c i * c j) * L i ((N^j) x) := by
        simp only [A,c,eval_finset_sum,eval_mul,eval_C]
      _ = ∑ i ∈ range (r+1), c i * L i (pathAt N r u x) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [form x,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,mul_assoc]
      _ = _ := by
        rw [form (s (pathAt N r u x))]
        simp only [appL,map_sum,map_smul,smul_eq_mul]
  have eq : A = C (l x) := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=k))).mono
    rintro u ⟨m,rfl⟩
    have hnat : s (pathAt N r (m:k) (s (pathAt N r (m:k) x))) = x :=
      actualOddRelativePathSignNat31 P f hf r m x hx hsx
    rw [Set.mem_setOf_eq,Polynomial.IsRoot.def,eval_sub,hA,hnat,eval_C,sub_self]
  have he := congrArg (fun p : k[X] => p.eval t) eq
  change A.eval t = (C (l x)).eval t at he
  rw [hA,eval_C] at he
  exact he

theorem actualOddRelativeHalfSignCommonCut31 (x : W P) :
    let s := actualOddPeriodFlip31 P
    let N : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
    ∃ q : ℕ, ∀ r ≥ q,
      (∀ i : ℕ, r < i → (N^i) x = 0) ∧
      (∀ i : ℕ, r < i → (N^i) (s x) = 0) ∧
      ∀ t : k, s (pathAt N r t (s (pathAt N r t x))) = x ∧
        pathAt N r t (s (pathAt N r t (s x))) = x := by
  let s := actualOddPeriodFlip31 P
  let N : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
  change ∃ q : ℕ, ∀ r ≥ q,
    (∀ i : ℕ, r < i → (N^i) x = 0) ∧
    (∀ i : ℕ, r < i → (N^i) (s x) = 0) ∧
    ∀ t : k, s (pathAt N r t (s (pathAt N r t x))) = x ∧
      pathAt N r t (s (pathAt N r t (s x))) = x
  have nil : LocallyNilpotent N := actualOddRelativeGaugeDeviationNilpotent31 P f hf
  obtain ⟨a,ha⟩ := nil x
  obtain ⟨b,hb⟩ := nil (s x)
  refine ⟨max a b, ?_⟩
  intro r hr
  have hx (i : ℕ) (hi : r < i) : (N^i) x = 0 :=
    ha i (lt_of_le_of_lt ((le_max_left _ _).trans hr) hi)
  have hsx (i : ℕ) (hi : r < i) : (N^i) (s x) = 0 :=
    hb i (lt_of_le_of_lt ((le_max_right _ _).trans hr) hi)
  have ss : s (s x) = x :=
    HigherReconstruction.Characteristic.Unfold.Smith.twice (chargeQ : E P → ℤ) x
  have hss (i : ℕ) (hi : r < i) : (N^i) (s (s x)) = 0 := by
    rw [ss]
    exact hx i hi
  refine ⟨hx, hsx, ?_⟩
  intro t
  exact ⟨actualOddRelativePathSignInverseAt31 P f hf r x hx hsx t,
    s.injective (actualOddRelativePathSignInverseAt31 P f hf r (s x) hsx hss t)⟩

#print axioms actualOddRelativeHalfSignCommonCut31
end HigherReconstruction.OddRoof.Taylor.Prism
end
