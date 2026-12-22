import HigherReconstruction.HR67GZOriginalDifferentialRowLengthSupport
import HigherReconstruction.HR67GZOriginalReverseGradientLength

/-! At output length exactly two, a degree −1 input to the same
normalized native differential is read only on the original reverse
arrows. This is a finite matrix for the first possible boundary
layer, not a comparison with an unprovided geometric tensor model. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal

open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Moser
open PCDual.GZ.OriginalTensorWords
open scoped Classical BigOperators

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)
local notation "Γq" => (PCDual.GZ.gamma q)

def originalQuadraticReversePath (a : J) : (PCDual.GZ.gamma q).Path :=
  ⟨q.dst a, [PCDual.GZ.reverse a], ⟨rfl, trivial⟩⟩

private theorem originalQuadraticReversePath_injective :
    Function.Injective (originalQuadraticReversePath q) := by
  intro a b h
  have hw := congrArg (fun p : (PCDual.GZ.gamma q).Path => p.arrows) h
  change ([Sum.inl (Sum.inr a)] : List (Letter I J)) = [Sum.inl (Sum.inr b)] at hw
  exact Sum.inr.inj (Sum.inl.inj (List.cons.inj hw).1)

private theorem originalShortDegreeNegOne_reverse
    (p : (PCDual.GZ.gamma q).Path) (hlen : p.arrows.length < 2)
    (hdegree : degree I (Letter I J) Γq p = -1) :
    ∃ a : J, p = originalQuadraticReversePath q a := by
  rcases p with ⟨v, w, hw⟩
  cases w with
  | nil =>
    change (0 : ℤ) = -1 at hdegree
    omega
  | cons b t =>
    change (b :: t).length < 2 at hlen
    have hnil : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
    subst t
    cases b with
    | inl b =>
      cases b with
      | inl a =>
        change (0 : ℤ) = -1 at hdegree
        omega
      | inr a =>
        have hv : q.dst a = v := hw.1
        subst v
        exact ⟨a, rfl⟩
    | inr i =>
      change (-2 : ℤ) = -1 at hdegree
      omega

variable [Fintype J]

theorem originalNativeLengthTwo_boundary_reverse_matrix
    (E : CoefficientDifferential (k:=k) Γq) (W : Series k J) (normal : Normal q W)
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (timeRows : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)
    (x : (PCDual.GZ.gamma q).Path → k) (hx : homogeneous (-1) x)
    (p : {p : (PCDual.GZ.gamma q).Path // p.arrows.length = 2}) :
    E.d x p.val = ∑ a : J,
      x (originalQuadraticReversePath q a) * originalReverseGradientAtLength q W a 2 p := by
  let r := originalQuadraticReversePath q
  let x₁ : (PCDual.GZ.gamma q).Path → k := ∑ a : J, x (r a) • (Pi.single (r a) (1 : k) : (PCDual.GZ.gamma q).Path → k)
  have hshort (z : (PCDual.GZ.gamma q).Path) (hz : z.arrows.length < 2) : x z = x₁ z := by
    change x z = (∑ a : J, x (r a) • (Pi.single (r a) (1 : k) : (PCDual.GZ.gamma q).Path → k)) z
    simp only [Finset.sum_apply, Pi.smul_apply]
    by_cases hd : degree I (Letter I J) Γq z = (-1 : ℤ)
    · obtain ⟨a, ha⟩ := originalShortDegreeNegOne_reverse q z hz hd
      change z = r a at ha
      subst z
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
      · rw [Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro b _ hb
        have hne : r a ≠ r b :=
          fun h => hb ((originalQuadraticReversePath_injective q) h).symm
        rw [Pi.single_eq_of_ne hne, smul_zero]
    · rw [hx z hd]
      symm
      apply Finset.sum_eq_zero
      intro a _
      have hne : z ≠ r a := by
        intro ha
        apply hd
        exact (congrArg (degree I (Letter I J) Γq) ha).trans
          (show degree I (Letter I J) Γq (r a) = -1 from rfl)
      rw [Pi.single_eq_of_ne hne, smul_zero]
  have hdp : E.d x p.val = E.d x₁ p.val :=
    originalNativeDifferential_raises_length E W normal rev timeRows 2 x x₁ hshort p.val (by
      change p.val.arrows.length < 2 + 1
      exact lt_of_eq_of_lt p.property (Nat.lt_succ_self 2))
  rw [hdp]
  change E.d (∑ a : J, x (r a) • (Pi.single (r a) (1 : k) : (PCDual.GZ.gamma q).Path → k)) p.val = _
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  have hmono : (Pi.single (r a) (1 : k) : (PCDual.GZ.gamma q).Path → k) =
      single (q:=q) (q.dst a) [reverse a] := by
    calc
      _ = atom (q:=Γq) (q.dst a) [reverse a] := (atom_path (k:=k) (q:=Γq) (r a)).symm
      _ = monomial Γq k (q.dst a) [reverse a] := (monomial_atom (q:=Γq) (k:=k) _ _).symm
      _ = _ := gamma_monomial_single (q:=q) (k:=k) _ _
  have ha : E.d (Pi.single (r a) (1 : k)) p.val = originalReverseGradientAtLength q W a 2 p := by
    rw [hmono, rev a p.val]
    exact (originalReverseGradientAtLength_eq q W a 2 p).symm
  exact congrArg (fun u : k => x (r a) * u) ha

#print axioms originalNativeLengthTwo_boundary_reverse_matrix
end HigherReconstruction.PCDual.GZ.Literal
end
