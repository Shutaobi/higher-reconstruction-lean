import HigherReconstruction.OddRoofGaugePositive
import HigherReconstruction.OddRoofOrbitValue

/-! Two finite-word identities needed for symmetrizing the printed odd
bar comparison. The binomial path is the existing ContactBarPower.pathAt;
no globally nilpotent operator or uniform Laurent support is substituted. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.BarLog
open Gauge Polynomial Finset

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem pathAt_double_same_bar_cut31 (N : Module.End k (W P)) (q : ℕ) (x : W P)
    (hx : ∀ i, q < i → (N^i) x = 0) (t : k) :
    pathAt N q t (pathAt N q t x) = pathAt N q (t+t) x := by
  have c : Commute N (1+N) := by
    change N * (1+N) = (1+N) * N
    rw [mul_add,add_mul,mul_one,one_mul]
  have hp (m i : ℕ) (hi : q < i) : (N^i) (((1+N)^m) x) = 0 := by
    change ((N^i) * (1+N)^m) x = 0
    rw [((c.pow_left i).pow_right m).eq,Module.End.mul_apply,hx i hi,map_zero]
  have hn (m : ℕ) :
      pathAt N q (m:k) (pathAt N q (m:k) x) = pathAt N q ((m:k)+(m:k)) x := by
    rw [path_nat_local N q m x hx]
    rw [path_nat_local N q m (((1+N)^m) x) (hp m)]
    rw [← Nat.cast_add,path_nat_local N q (m+m) x hx,pow_add,Module.End.mul_apply]
  apply Finsupp.ext
  intro w
  let l : W P →ₗ[k] k := Finsupp.lapply w
  let A : k[X] := ∑ i ∈ range (q+1), ∑ j ∈ range (q+1),
    (binomial k i * binomial k j) * C (l ((N^i) ((N^j) x)))
  let B : k[X] := ∑ i ∈ range (q+1),
    (binomial k i).comp ((Polynomial.X : k[X]) + Polynomial.X) * C (l ((N^i) x))
  have hA (u : k) : A.eval u = l (pathAt N q u (pathAt N q u x)) := by
    simp [A,pathAt,eval_finset_sum,LinearMap.sum_apply,Finset.mul_sum,mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have commutePowers : (N^i) * (N^j) = (N^j) * (N^i) := calc
      _ = N^(i+j) := (pow_add N i j).symm
      _ = N^(j+i) := congrArg (fun n : ℕ => N^n) (Nat.add_comm i j)
      _ = _ := pow_add N j i
    have sameEntry : (N^i) ((N^j) x) = (N^j) ((N^i) x) := by
      simpa only [Module.End.mul_apply] using LinearMap.congr_fun commutePowers x
    exact congrArg (fun z : W P => (binomial k i).eval u *
      ((binomial k j).eval u * l z)) sameEntry
  have hB (u : k) : B.eval u = l (pathAt N q (u+u) x) := by
    simp [B,pathAt,eval_finset_sum,LinearMap.sum_apply]
  have e : A = B := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=k))).mono
    rintro u ⟨m,rfl⟩
    rw [Set.mem_setOf_eq,Polynomial.IsRoot.def,eval_sub,hA,hB,hn m,sub_self]
  change l (pathAt N q t (pathAt N q t x)) = l (pathAt N q (t+t) x)
  exact (hA t).symm.trans ((congrArg (fun p : k[X] => p.eval t) e).trans (hB t))

/-- At a common finite word cut, exactly the path value at one half,
squared, recovers the original unipotent map on that word. -/
theorem pathAt_half_same_bar_cut31 (N : Module.End k (W P)) (q : ℕ) (x : W P)
    (hx : ∀ i, q < i → (N^i) x = 0) :
    pathAt N q (2:k)⁻¹ (pathAt N q (2:k)⁻¹ x) = (1+N) x := by
  have h := pathAt_double_same_bar_cut31 P N q x hx (2:k)⁻¹
  rw [show (2:k)⁻¹ + (2:k)⁻¹ = 1 by norm_num] at h
  exact h.trans (by simpa only [Nat.cast_one,pow_one] using path_nat_local N q 1 x hx)

/- Multiplying the literal adjusted comparison by a finite polynomial
of a source-stabilizing deviation keeps the identical two bar
differentials. Constructing the relative deviation and its corrected
coalgebra is a separate step. -/
omit [CharZero k] in
theorem pathAt_preserves_odd_bar_endpoints31 {f U V : Arrays P}
    (chain : Intertwines P f U V) (N : Module.End k (W P))
    (fix : Commute N (insertionBar (gr P) U)) (q : ℕ) (t : k) :
    ((expand f).comp (pathAt N q t)).comp (insertionBar (gr P) U) =
      (insertionBar (gr P) V).comp ((expand f).comp (pathAt N q t)) := by
  let d := insertionBar (gr P) U
  have hc (x : W P) : pathAt N q t (d x) = d (pathAt N q t x) := by
    simp only [pathAt,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
    apply sum_congr rfl
    intro i _
    exact congrArg (fun z : W P => (binomial k i).eval t • z)
      (LinearMap.congr_fun (fix.pow_left i).eq x)
  apply LinearMap.ext
  intro x
  change expand f (pathAt N q t (d x)) = insertionBar (gr P) V (expand f (pathAt N q t x))
  rw [hc]
  exact LinearMap.congr_fun chain (pathAt N q t x)

#print axioms pathAt_double_same_bar_cut31
#print axioms pathAt_half_same_bar_cut31
#print axioms pathAt_preserves_odd_bar_endpoints31
end HigherReconstruction.OddRoof.Taylor.Prism
end
