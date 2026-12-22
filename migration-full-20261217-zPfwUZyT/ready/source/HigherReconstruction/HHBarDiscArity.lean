import HigherReconstruction.HHBarDiscSymmetric
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Incidence data for the graphs with scalar coefficients. The arity
equation is the top-dimensional equality; the lower bounds below are
consequences, not additional assumptions. -/
namespace Smith

structure Profile (I : Type*) where
  valence : List ℕ
  active : 1 ≤ valence.length
  cubic : ∀ b ∈ valence, 3 ≤ b
  internal : List (List I)
  vertices : internal.length = valence.length
  external : List (List I)
  edges : (internal.map List.length).sum + (external.map List.length).sum = valence.sum
  dimension : external.length + 2*valence.length = valence.sum+2

theorem valence_lower (v : List ℕ) (e : ∀ b ∈ v, 3 ≤ b) : 3*v.length ≤ v.sum := by
  induction v with
  | nil => simp
  | cons b v ih =>
    have h := ih (fun a ha => e a (List.mem_cons_of_mem _ ha))
    have f := e b List.mem_cons_self
    rw [List.length_cons,List.sum_cons]
    omega

namespace Profile
variable {I : Type*} (P : Profile I)

theorem arity : P.valence.length+2 ≤ P.external.length := by
  have e := valence_lower P.valence P.cubic
  have s := P.dimension
  omega

theorem min_arity : 3 ≤ P.external.length := by
  have a := P.active
  have b := P.arity
  omega

theorem drop (e : ∀ s ∈ P.internal, s = []) :
    ((P.external.map List.length).sum : ℤ) =
    (P.external.length:ℤ) + 2*(P.valence.length:ℤ) - 2 := by
  have z : (P.internal.map List.length).sum = 0 := by
    have u (v : List (List I)) (h : ∀ s ∈ v, s = []) :
        (v.map List.length).sum = 0 := by
      induction v with
      | nil => rfl
      | cons s v ih =>
        rw [List.map_cons,List.sum_cons,h s List.mem_cons_self,List.length_nil,zero_add]
        exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact u _ e
  have edge := P.edges
  have dim := P.dimension
  omega

end Profile
end Smith

#print axioms Smith.Profile.arity
#print axioms Smith.Profile.drop
end HigherReconstruction.Characteristic.Unfold
