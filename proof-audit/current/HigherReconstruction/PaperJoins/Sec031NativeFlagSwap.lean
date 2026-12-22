import HigherReconstruction.HHAngularCFRaw9
import HigherReconstruction.DiagonalAngularStarAnalytic
import HigherReconstruction.HHAngularEdgeDerivative
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow PolyComparison
open scoped Classical BigOperators
namespace NativeIncomingOrder31

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

omit [CharZero k] [Fintype I] [DecidableEq I] in
/-- Both actual theta operators, on the whole native exterior module including
all of its Laurent coefficients. This is the existing mathlib anticommutation
law instantiated on the project’s original projections, not an extra axiom. -/
theorem actual_theta_anti (i j : I) (x : Exterior k I) :
    D k i (D k j x) = -(D k j (D k i x)) := by
  let f (h : I) : (I → AddMonoidAlgebra k ℤ) →ₗ[AddMonoidAlgebra k ℤ] AddMonoidAlgebra k ℤ :=
    LinearMap.proj (R:=AddMonoidAlgebra k ℤ) (φ:=fun _ : I => AddMonoidAlgebra k ℤ) h
  change CliffordAlgebra.contractLeft (Q:=0) (f i)
      (CliffordAlgebra.contractLeft (Q:=0) (f j) x) =
    -(CliffordAlgebra.contractLeft (Q:=0) (f j)
      (CliffordAlgebra.contractLeft (Q:=0) (f i) x))
  exact CliffordAlgebra.contractLeft_comm (Q:=0) (f i) (f j) x

/-- Every suffix may be arbitrary: it consists of k-linear operations. This
does not claim that two arbitrary Hit constructors commute with each other. -/
private theorem negative_tail (P : Palette k I) (x : Exterior k I)
    (hs : List (Laurent.Hit k I)) :
    Laurent.incoming P (-x) hs = -(Laurent.incoming P x hs) := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
    change Laurent.incoming P (h.act P (-x)) hs =
      -(Laurent.incoming P (h.act P x) hs)
    rw [map_neg]
    exact ih _

private theorem split_at (P : Palette k I) (x : Exterior k I)
    (l r : List (Laurent.Hit k I)) :
    Laurent.incoming P x (l ++ r) = Laurent.incoming P (Laurent.incoming P x l) r := by
  simp only [Laurent.incoming, List.foldl_append]

/-- The two adjacent colours are the actual CF graph flag values. Prefix and
suffix are not empty assumptions. This applies to the literal ordered arrival
list when both adjacent moved edges have this same target vertex. -/
theorem original_theta_arrival_swap (P : Palette k I) (x : Exterior k I)
    (pre post : List (Laurent.Hit k I)) (i j : I) :
    Laurent.incoming P x
      (pre ++ ((flag (some i)).hit k :: (flag (some j)).hit k :: post)) =
    -(Laurent.incoming P x
      (pre ++ ((flag (some j)).hit k :: (flag (some i)).hit k :: post))) := by
  simp only [split_at]
  change Laurent.incoming P (D k j (D k i (Laurent.incoming P x pre))) post =
    -(Laurent.incoming P (D k i (D k j (Laurent.incoming P x pre))) post)
  rw [actual_theta_anti j i (Laurent.incoming P x pre), negative_tail]

/-- All unshifted native words are killed by du, since the actual palette
spans them over k and du kills each of its representatives at period 0. -/
private theorem constants_in_kernel (P : Palette k I) :
    Submodule.span k P.S ≤ LinearMap.ker (Laurent.du P) := by
  apply Submodule.span_le.mpr
  intro x hx
  change Laurent.du P x = 0
  let a : P.S := ⟨x,hx⟩
  have hp : period k (0 : ℤ) = 1 := rfl
  simpa only [hp, one_smul, Int.cast_zero, zero_smul] using
    Laurent.du_pure P (0 : ℤ) a

private theorem D_word_constant (P : Palette k I) (i : I) (w : List I) :
    D k i (Unary.wedge k w) ∈ Submodule.span k P.S := by
  have prepend (j : I) {y : Exterior k I} (hx : y ∈ Submodule.span k P.S) :
      theta k j * y ∈ Submodule.span k P.S := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w,hw⟩ := P.word hy
      rw [← hw, ← wedge_cons]
      exact P.span ⟨j :: w, rfl⟩
    | zero =>
      rw [mul_zero]
      exact (Submodule.span k P.S).zero_mem
    | add y z _ _ hy hz =>
      rw [mul_add]
      exact (Submodule.span k P.S).add_mem hy hz
    | smul a y _ hy =>
      rw [mul_smul_comm]
      exact (Submodule.span k P.S).smul_mem a hy
  induction w with
  | nil =>
    change D k i (1 : Exterior k I) ∈ Submodule.span k P.S
    rw [D_one]
    exact (Submodule.span k P.S).zero_mem
  | cons j w ih =>
    rw [wedge_cons, D_cons]
    apply (Submodule.span k P.S).sub_mem
    · by_cases h : i = j
      · rw [if_pos h]
        exact P.span ⟨w,rfl⟩
      · rw [if_neg h]
        exact (Submodule.span k P.S).zero_mem
    · exact prepend j ih

/-- Mixed native graph hits commute on the entire original Laurent exterior
module, not just a constant-period word. No commutation axiom, choice of
palette basis ordering, absence of negative exponents, or analytic input. -/
theorem actual_du_theta (P : Palette k I) (i : I) (x : Exterior k I) :
    Laurent.du P (D k i x) = D k i (Laurent.du P x) := by
  let δ : Module.End k (Exterior k I) := (Graph.diff k i).restrictScalars k
  have over_period (z : ℤ) (y : Exterior k I) :
      D k i (period k z • y) = period k z • D k i y :=
    map_smul (Graph.diff k i) _ _
  have over_k (r : k) (y : Exterior k I) :
      D k i (r • y) = r • D k i y := map_smul δ _ _
  have h : (Laurent.du P).comp δ = δ.comp (Laurent.du P) := by
    apply P.basic.ext
    rintro ⟨a,z⟩
    change Laurent.du P (D k i (P.basic (a,z))) = D k i (Laurent.du P (P.basic (a,z)))
    obtain ⟨w,hw⟩ := P.word a.property
    have hconst : D k i a.val ∈ Submodule.span k P.S := by
      rw [← hw]
      exact D_word_constant P i w
    have hz : Laurent.du P (D k i a.val) = 0 := constants_in_kernel P hconst
    rw [P.basic_eq]
    change Laurent.du P (D k i (period k z • a.val)) =
      D k i (Laurent.du P (period k z • a.val))
    rw [over_period, Laurent.du_shift, hz, smul_zero, zero_add,
      Laurent.du_pure, over_k, over_period]
  exact DFunLike.congr_fun h x

theorem original_mixed_arrival_swap (P : Palette k I) (x : Exterior k I)
    (pre post : List (Laurent.Hit k I)) (i : I) :
    Laurent.incoming P x
      (pre ++ ((flag (none : Option I)).hit k :: (flag (some i)).hit k :: post)) =
    Laurent.incoming P x
      (pre ++ ((flag (some i)).hit k :: (flag (none : Option I)).hit k :: post)) := by
  simp only [split_at]
  change Laurent.incoming P (D k i (((Laurent.du P)^1) (Laurent.incoming P x pre))) post =
    Laurent.incoming P (((Laurent.du P)^1) (D k i (Laurent.incoming P x pre))) post
  rw [pow_one, actual_du_theta]

/-- Exhaustive square on the actual two-valued CF graph colour map, and
only that map. A general Laurent.Hit is deliberately NOT asserted to obey
this rule. A common target changes the wedge sign exactly for two some's. -/
theorem original_flag_arrival_swap (P : Palette k I) (x : Exterior k I)
    (pre post : List (Laurent.Hit k I)) (c d : Option I) :
    Laurent.incoming P x (pre ++ ((flag c).hit k :: (flag d).hit k :: post)) =
      if c.isSome && d.isSome then
        -(Laurent.incoming P x (pre ++ ((flag d).hit k :: (flag c).hit k :: post)))
      else Laurent.incoming P x (pre ++ ((flag d).hit k :: (flag c).hit k :: post)) := by
  cases c with
  | none =>
    cases d with
    | none => rfl
    | some j => exact original_mixed_arrival_swap P x pre post j
  | some i =>
    cases d with
    | none => exact (original_mixed_arrival_swap P x pre post i).symm
    | some j => exact original_theta_arrival_swap P x pre post i j

#print axioms actual_du_theta
#print axioms original_flag_arrival_swap

/-- This square has the ORIGINAL graph, chart, coordinates, palette-free
analytic object and normalizing factor. Only the ROW index is pulled back.
An arbitrary Measure has no such conclusion in general. -/
theorem actual_chart_rows_relabel {K k : Type} [Field K] [LinearOrder K] [Field k]
    {b m : ℕ} (A : Star.Analytic K k) (G : Graph b m) (σ : Equiv.Perm (Slot b m)) :
    (A.volumes b m).scalar ((A.volumes b m).integrate
       (fun x => ((G.rows x.val).submatrix σ id).det)) =
      ((Equiv.Perm.sign σ : ℤ) : k) * (A.volumes b m).weight G := by
  let F : OpenChart K b m → K := fun x => (G.rows x.val).det
  let Fσ : OpenChart K b m → K := fun x => ((G.rows x.val).submatrix σ id).det
  change A.scalar (A.chart b m Fσ / A.τ ^ Fintype.card (Slot b m)) =
    ((Equiv.Perm.sign σ : ℤ) : k) *
      A.scalar (A.chart b m F / A.τ ^ Fintype.card (Slot b m))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · have hh : Fσ = F := by
      funext x
      change ((G.rows x.val).submatrix σ id).det = (G.rows x.val).det
      rw [Matrix.det_permute, h]
      simp
    rw [hh, h]
    simp
  · have hh : Fσ = -F := by
      funext x
      change ((G.rows x.val).submatrix σ id).det = -(G.rows x.val).det
      rw [Matrix.det_permute, h]
      simp
    rw [hh, h, A.negative, neg_div, map_neg]
    simp

#print axioms actual_chart_rows_relabel
#print axioms actual_theta_anti
#print axioms original_theta_arrival_swap

end NativeIncomingOrder31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
end
