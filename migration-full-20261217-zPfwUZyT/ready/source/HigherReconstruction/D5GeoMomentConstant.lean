import HigherReconstruction.D5GeoMomentLift

/-!
# The ordinary D₅ family: concrete marked isomorphisms A_c → A₀

This module concerns the actual two-sided closed path presentations.
A geometric realization of those presentations is a separate assertion.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

open Ordered
attribute [local instance] Ordered.scalars

variable [CharZero K]

theorem time_tangent (c : K) : TangentTime (T c) :=
  antitone (ideal K) (x K) (by decide : 2≤6) (T_level c)

theorem arc_after_time (c : K) :
    atT (T c) (time_tangent c) ∘ Weyl.diskArc c =
      Weyl.cartanArc (constants K) (T c) c := by
  have s := atT_spec (time_tangent c)
  have e := Weyl.map_arc (atT (T c) (time_tangent c)) PowerSeries.C (t:Base K) c
  rw [s.1,s.2] at e
  exact e

theorem to_zero (c : K) :
    ∃ g : Identification (Weyl.diskArc c) (x K),
      g.iso (algebraMap (Base K) (Quot c) t) = (T c : Target K) ∧
        Tangent (x K) (fun j => g.iso (standard (Weyl.diskArc c) j)) := by
  apply moment_lift (has_leading c) (has_leading (0:K)) nondegenerate (time_tangent c)
  rw [arc_after_time]
  exact lift_condition c

def φ (c : K) : Identification (Weyl.diskArc c) (x K) := (to_zero c).choose

theorem φ_on_time (c : K) : (φ c).iso (algebraMap (Base K) (Quot c) t) =
    algebraMap (Base K) (Target K) t - (PowerSeries.C c * half) • cycle (0:K) :=
  (to_zero c).choose_spec.1.trans (coe_T c)

theorem φ_on_arrows (c : K) :
    Tangent (x K) (fun j => (φ c).iso (standard (Weyl.diskArc c) j)) :=
  (to_zero c).choose_spec.2

def compare (c d : K) : Identification (Weyl.diskArc c) (Weyl.diskArc d) :=
  (φ c).trans (φ d).symm

theorem constant_ordinary (c d : K) :
    ∃ g : Quot c ≃ₐ[K] Quot d,
      (∀ i, g (vtx (ideal K) (Weyl.diskArc c) i) = vtx (ideal K) (Weyl.diskArc d) i) ∧
      (∀ p n, g p ∈ depth (Weyl.diskArc d) n ↔ p ∈ depth (Weyl.diskArc c) n) ∧
      (∀ q n, g.symm q ∈ depth (Weyl.diskArc c) n ↔ q ∈ depth (Weyl.diskArc d) n) :=
  ⟨(compare c d).iso,(compare c d).marked,(compare c d).jets,(compare c d).inverse_jets⟩

theorem comparison_coherent (c d g : K) (p : Quot c) :
    (compare d g).iso ((compare c d).iso p) = (compare c g).iso p := by
  change (φ g).iso.symm ((φ d).iso ((φ d).iso.symm ((φ c).iso p))) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
