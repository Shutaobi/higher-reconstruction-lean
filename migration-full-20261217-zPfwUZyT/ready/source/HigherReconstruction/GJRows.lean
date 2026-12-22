import HigherReconstruction.GRFinal

/-!
# Closed images of arbitrary row-finite linear maps of coefficient products
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

variable {Y Z : Type u}

def FiniteRows (D : (Y → k) →ₗ[k] (Z → k)) : Prop :=
  ∀ z, ∃ s : Finset Y, ∀ x y : Y → k, (∀ i ∈ s, x i = y i) → D x z = D y z

theorem extend_linear {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (A : V →ₗ[k] W) (B : V →ₗ[k] k)
    (hk : LinearMap.ker A ≤ LinearMap.ker B) :
    ∃ L : W →ₗ[k] k, ∀ y, L (A y) = B y := by
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨L,hL⟩ := (B.comp s).exists_extend
  refine ⟨L,fun y => ?_⟩
  have eq : A.rangeRestrict (s (A.rangeRestrict y)) = A.rangeRestrict y :=
    LinearMap.congr_fun hs _
  have hz : B (s (A.rangeRestrict y) - y) = 0 := by
    apply hk
    rw [LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val eq)
  rw [map_sub] at hz
  exact (LinearMap.congr_fun hL (A.rangeRestrict y)).trans (sub_eq_zero.mp hz)

/-- A linear functional on the finite-support rows giving the required
right hand sides extends to *all* test functionals. Here consistency
comes from simultaneous solvability on every finite set of outputs. -/
theorem extend_equations (D : (Y → k) →ₗ[k] (Z → k)) (b : Z → k)
    (h : ∀ t : Finset Z, ∃ x, ∀ i ∈ t, D x i = b i) :
    ∃ L : ((Y → k) →ₗ[k] k) →ₗ[k] k,
      ∀ z, L ((LinearMap.proj z).comp D) = b z := by
  let A := Finsupp.linearCombination k (fun z : Z => (LinearMap.proj z).comp D)
  let B := Finsupp.linearCombination k b
  have hk : LinearMap.ker A ≤ LinearMap.ker B := by
    intro y hy
    obtain ⟨x,hx⟩ := h y.support
    have hy' : A y x = 0 := LinearMap.congr_fun (show A y = 0 from hy) x
    change B y = 0
    refine Eq.trans ?_ hy'
    unfold A B
    rw [Finsupp.linearCombination_apply,Finsupp.linearCombination_apply,
        Finsupp.sum,Finsupp.sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,hx _ hi]
  obtain ⟨L,ext⟩ := extend_linear A B hk
  exact ⟨L,fun z => by simpa [A,B] using ext (Finsupp.single z 1)⟩

theorem row_eval (L : ((Y → k) →ₗ[k] k) →ₗ[k] k) (φ : (Y → k) →ₗ[k] k)
    (s : Finset Y) (h : ∀ x y : Y → k, (∀ i ∈ s, x i = y i) → φ x = φ y) :
    L φ = φ (fun i => L (LinearMap.proj i)) := by
  let g := fun i : Y => (fun j : Y => if j=i then (1:k) else 0)
  have apply (x : Y → k) : φ x = ∑ i ∈ s, x i • φ (g i) := by
    rw [h x (∑ i ∈ s, x i • g i) (by intro j hj;simp [Finset.sum_apply,g,hj]),map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have eq : φ = ∑ i ∈ s, φ (g i) • (LinearMap.proj i : (Y → k) →ₗ[k] k) := by
    apply LinearMap.ext
    intro x
    rw [apply,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [apply (fun i => L (LinearMap.proj i))]
  apply (congrArg L eq).trans
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem closed_image {D : (Y → k) →ₗ[k] (Z → k)} (hd : FiniteRows D) (b : Z → k)
    (h : ∀ t : Finset Z, ∃ x, ∀ i ∈ t, D x i = b i) : ∃ x, D x = b := by
  obtain ⟨L,hL⟩ := extend_equations D b h
  refine ⟨fun i => L (LinearMap.proj i),?_⟩
  funext z
  obtain ⟨s,hs⟩ := hd z
  exact (row_eval L ((LinearMap.proj z).comp D) s hs).symm.trans (hL z)

#print axioms extend_equations
#print axioms row_eval
#print axioms closed_image
end HigherReconstruction.PCDual.GZ.Jacobi
