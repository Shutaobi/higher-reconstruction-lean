import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31
import Mathlib.Topology.Order.OrderClosed
import Batteries.Tactic.OpenPrivate

/-! The original ground-label order stays weakly ordered in every
actual retained factor, because real centering and positive scaling
cannot reverse it. This gives the genuine interval condition for
ground labels belonging to a common collision child. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31ARRTWOpenClusterToRaw31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31

variable {b n : ℕ}

theorem cf31ARRTWRetainedGround_order31 (B : CF31ARRTWRetainedSubset31 b n)
    (i j : Fin n) (hi : .inr (.inr i) ∈ B.val) (hj : .inr (.inr j) ∈ B.val)
    (hij : i ≤ j) (w : CF31ARRTWEllipsoidProduct31 b n)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n) :
    ((w B).val ⟨.inr (.inr i),hi⟩).1 ≤ ((w B).val ⟨.inr (.inr j),hj⟩).1 := by
  let X := CF31ARRTWEllipsoidProduct31 b n
  let a : ↥B.val := ⟨.inr (.inr i),hi⟩
  let d : ↥B.val := ⟨.inr (.inr j),hj⟩
  let f (w : X) := ((w B).val a).1
  let g (w : X) := ((w B).val d).1
  have hval : Continuous (fun v : CF31ARRTWEllipsoid (↥B.val) => v.val) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  have hf : Continuous f := ((continuous_apply a).comp (hval.comp (continuous_apply B))).fst
  have hg : Continuous g := ((continuous_apply d).comp (hval.comp (continuous_apply B))).fst
  have hA : IsClosed {w : X | f w ≤ g w} := isClosed_le hf hg
  have hinc : Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=n)) ⊆ {w : X | f w ≤ g w} := by
    rintro _ ⟨U,rfl⟩
    let Z := cf31DoubleOpenPoint U
    let ρ := cf31ARRTWClusterRadius31 B.val Z
    let c := (cf31ARRTWClusterCenter31 B.val Z).1
    have hρ : 0 < ρ :=
      cf31ARRTWClusterRadius_pos31 B.val B.property Z (cf31DoubleOpenPoint_injective U)
    have hread (q : ↥B.val) : (cf31ARRTWOpenEllipsoid31 U B).val q =
        cf31ARRTWClusterShape31 B.val Z q.val :=
      (cf31ARRTWOpenEllipsoid_at31 U B q).trans
        (cf31ARRTWOpenClusterToRaw31 U B.val ⟨q.val,q.property⟩ q.val)
    change ((cf31ARRTWOpenEllipsoid31 U B).val a).1 ≤ ((cf31ARRTWOpenEllipsoid31 U B).val d).1
    rw [hread a,hread d]
    change ρ⁻¹ * (U.real i - c) ≤ ρ⁻¹ * (U.real j - c)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (U.ordered.monotone hij) c) (inv_pos.mpr hρ).le
  exact closure_minimal hinc hA hw

#print axioms cf31ARRTWRetainedGround_order31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
