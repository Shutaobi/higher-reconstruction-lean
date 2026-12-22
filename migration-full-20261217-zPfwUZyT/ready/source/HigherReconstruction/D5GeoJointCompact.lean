import HigherReconstruction.D5GeoJointComplete

/-! # Linear compactness of a finite tuple of completed path spaces -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

open Filtered
open CompletedPathProduct (shortWords mem_shortWords)
open Edge
instance : Fintype Edge where
  elems := {u₁,u₂,Edge.plus,Edge.minus,v₁,v₂,qplus,qminus}
  complete a := by cases a <;> simp

local instance : Module K (P K) := Module.compHom (P K) (algebraMap K (Base K))

local instance : IsScalarTower K (Base K) (P K) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable (ι : Type*)
abbrev Word (n : ℕ) := {w : List Edge // w ∈ shortWords n}
abbrev Samples (K : Type*) (n : ℕ) := ι → V → Word n → Fin n → K

def read (K : Type*) [Field K] (n : ℕ) : (ι → P K) →ₗ[K] Samples ι K n :=
  LinearMap.pi fun i => LinearMap.pi fun v => LinearMap.pi fun w => LinearMap.pi fun j =>
    ((PowerSeries.coeff j.val).comp ((coeff (R:=Base K) v w.val).restrictScalars K)).comp
      (LinearMap.proj i)

def tuple (K : Type*) [Field K] (n : ℕ) : Submodule (Base K) (ι → P K) :=
  Submodule.pi Set.univ fun _ => F K n

theorem read_zero (n : ℕ) (x : ι → P K) (h : read ι K n x = 0) : x ∈ tuple ι K n := by
  intro i _
  change x i ∈ F K n
  rw [F_iff]
  intro v w j hj
  have hw : w ∈ shortWords n := (mem_shortWords _ _).mpr (by omega)
  exact congrFun (congrFun (congrFun (congrFun h i) v) ⟨w,hw⟩) ⟨j,by omega⟩

theorem small [Fintype ι] : Small (tuple ι K) := by
  intro n
  exact finite_kernels n (read ι K n) (read_zero ι n)

theorem tuple_zero : tuple ι K 0 = ⊤ := by
  apply top_unique
  intro x _ i _
  rw [F_zero];trivial

variable [Fintype ι]
  (b : Weyl.Vec (Base K)) (f : (ι → P K) →ₗ[Base K] A (ideal K) b)
  (filtered : ∀ n x, (∀ i, x i ∈ F K n) → f x ∈ cut (ideal K) b n)

include filtered in
theorem closed_map (y : A (ideal K) b)
    (approx : ∀ n, ∃ z, f z-y ∈ cut (ideal K) b n) : ∃ z, f z=y :=
  closed_image (of_pi complete_paths) (small ι) (tuple_zero ι)
    (antitone _ _) (closed_zero _ _) (fun n x hx => filtered n x fun i => hx i trivial) approx


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
