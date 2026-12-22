import HigherReconstruction.KoszulHessian
import HigherReconstruction.KoszulWick

/-!
# Lemma 2.2: the diagonal Hessian product comparison

Work in the actual Clifford and exterior algebras on the zero slot
and all coordinate slots. The field need not be finite-dimensional.
For the manuscript, R = P[u^{±1}], w₀ = uF, wᵢ = uFᵢ, δⱼ = ∂ⱼ,
and the scale is -1/2. The sign/scale are explicit below.
-/

namespace HigherReconstruction.KoszulHessianProduct

open KoszulHessian KoszulWick

noncomputable section

variable {k R I : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [Fintype I] [DecidableEq I]

variable (δ : I → Derivation k R R) (w : Option I → R) (scale : R)

abbrev D := Module.Dual R (Option I → R)

def hessRow (j : I) : D (I := I) (R := R) :=
  scale • row (discard0 (fun i ↦ δ j (w i)))

def hessBilin : LinearMap.BilinForm R (Option I → R) :=
  ∑ j, (LinearMap.proj (some j)).smulRight (hessRow δ w scale j)

def hessPairs : List (DualPair R (Option I → R)) :=
  (Finset.univ : Finset I).toList.map (fun j ↦ (LinearMap.proj (some j), hessRow δ w scale j))

theorem rows_sum {V : Type*} [AddCommGroup V] [Module R V]
    (v : V) (L : List (DualPair R V)) :
    rows v L = (L.map (fun p ↦ p.1 v • p.2)).sum := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    simp only [rows, List.map_cons, List.sum_cons, ih]

omit [DecidableEq I] in
theorem decompose (v : Option I → R) :
    rows v (hessPairs δ w scale) = hessBilin δ w scale v := by
  rw [rows_sum]
  simp only [hessPairs, List.map_map, Function.comp_apply, Finset.sum_map_toList,
    hessBilin, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem hessBilin_basis (i j : Option I) :
    hessBilin δ w scale (Pi.single i 1) (Pi.single j 1) =
      match i, j with
      | some i, some j => scale * δ i (w (some j))
      | _, _ => 0 := by
  rw [hessBilin, LinearMap.sum_apply, LinearMap.sum_apply]
  simp only [LinearMap.smulRight_apply, LinearMap.proj_apply,
    LinearMap.smul_apply, hessRow, row_basis, smul_eq_mul]
  cases i with
  | none => simp
  | some i =>
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    cases j <;> simp [discard0]

omit [DecidableEq I] in
/-- Two generators satisfy exactly the symmetric Hessian
anticommutator. The zeroth slot does not appear in this bilinear form. -/
theorem anticommutator (v v' : Option I → R) :
    let B := hessBilin δ w scale
    (CliffordAlgebra.ι B.toQuadraticMap v * CliffordAlgebra.ι B.toQuadraticMap v' +
      CliffordAlgebra.ι B.toQuadraticMap v' * CliffordAlgebra.ι B.toQuadraticMap v) =
        algebraMap R (Clif B) (B v v' + B v' v) := by
  dsimp only
  rw [CliffordAlgebra.ι_mul_ι_add_swap, LinearMap.BilinMap.polar_toQuadraticMap]

/-- The Hessian row is null on cycles for the *computed* row and
differential, including the ξ₀ correction. -/
theorem row_boundary
    (weights : ∀ j, δ j (w none) = w (some j))
    (j : I) (x : Forms R (Option I)) (hx : c (row w) x = 0) :
    ∃ q, c (row w) q = c (hessRow δ w scale j) x := by
  have h := hessian_homotopy (δ j) w j (weights j) x hx
  refine ⟨-(scale •
    (coeffDer (δ j) x +
      ExteriorAlgebra.ι R (Pi.single (some j) 1) * c (LinearMap.proj none) x)), ?_⟩
  simp only [hessRow, c, map_neg, map_smul, LinearMap.smul_apply, h, smul_neg]

/-- Exterior symbols of Clifford products agree with wedge products on
cohomology, via an explicit boundary. The descent to cohomology uses
symbol_contract, an actual chain comparison, not an assumed product law. -/
theorem hessian_product_boundary
    (weights : ∀ j, δ j (w none) = w (some j))
    (x y : Clif (hessBilin δ w scale))
    (hx : CliffordAlgebra.contractLeft (row w) x = 0)
    (hy : CliffordAlgebra.contractLeft (row w) y = 0) :
    ∃ b, c (row w) b =
      symbol (hessBilin δ w scale) (x * y) -
        symbol (hessBilin δ w scale) x * symbol (hessBilin δ w scale) y := by
  apply product_boundary (row w) (hessBilin δ w scale) (hessPairs δ w scale)
    (decompose δ w scale) _ x y hx hy
  intro p hp z hz
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact row_boundary δ w scale weights j z hz

#print axioms decompose
#print axioms hessBilin_basis
#print axioms anticommutator
#print axioms row_boundary
#print axioms hessian_product_boundary

end

end HigherReconstruction.KoszulHessianProduct
