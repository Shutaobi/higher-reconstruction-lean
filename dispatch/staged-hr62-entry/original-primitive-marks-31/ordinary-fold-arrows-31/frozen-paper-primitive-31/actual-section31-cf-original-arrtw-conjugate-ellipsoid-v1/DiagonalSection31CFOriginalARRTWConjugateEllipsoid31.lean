import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

/-! ARRTW §3.5 uses the conjugate copy of the same Type-I cluster.
This is the reflection of the original doubled labels; it fixes every
ground label. The radius is unchanged, while its center and coordinates
are reflected. No orientation change of the harmonic target is made. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped BigOperators

open private cf31ARRTWClusterCenter_map31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31
open private cf31ARRTWClusterRadius_map31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31

variable {b n : ℕ}

/-- The involution on the actual doubled labels, not the involution on
ordered edges (the reflected source leaf is a different edge read). -/
def cf31ARRTWDoubledConjugate31 (b n : ℕ) :
    CFDoubleLabels31 b n ≃ CFDoubleLabels31 b n where
  toFun
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl i
    | .inr (.inr j) => .inr (.inr j)
  invFun
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl i
    | .inr (.inr j) => .inr (.inr j)
  left_inv := by rintro (i | (i | j)) <;> rfl
  right_inv := by rintro (i | (i | j)) <;> rfl

theorem cf31ARRTWDoubledConjugate_open31 (U : CFConfPlus31 ℝ b n)
    (j : CFDoubleLabels31 b n) :
    cf31DoubleOpenPoint U (cf31ARRTWDoubledConjugate31 b n j) = bar (cf31DoubleOpenPoint U j) := by
  rcases j with i | (i | j)
  · rfl
  · apply Prod.ext
    · rfl
    · change (U.air i).2 = -(-(U.air i).2)
      exact (neg_neg _).symm
  · apply Prod.ext
    · rfl
    · change (0:ℝ) = -0
      exact (neg_zero : -(0:ℝ) = 0).symm

private theorem cf31ARRTWClusterCenter_bar31 {J : Type*} (S : Finset J)
    (z : J → ℝ × ℝ) :
    cf31ARRTWClusterCenter31 S (fun j => bar (z j)) = bar (cf31ARRTWClusterCenter31 S z) := by
  apply Prod.ext
  · rfl
  · change (∑ j ∈ S, -(z j).2) / (S.card:ℝ) =
      -((∑ j ∈ S, (z j).2) / (S.card:ℝ))
    rw [Finset.sum_neg_distrib, neg_div]

private theorem cf31ARRTWClusterRadius_bar31 {J : Type*} (S : Finset J)
    (z : J → ℝ × ℝ) :
    cf31ARRTWClusterRadius31 S (fun j => bar (z j)) = cf31ARRTWClusterRadius31 S z := by
  unfold cf31ARRTWClusterRadius31 cf31ARRTWClusterMoment31
  rw [cf31ARRTWClusterCenter_bar31]
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro j _
  change ((z j).1-(cf31ARRTWClusterCenter31 S z).1)^2 +
    (-(z j).2-(-(cf31ARRTWClusterCenter31 S z).2))^2 =
    ((z j).1-(cf31ARRTWClusterCenter31 S z).1)^2 +
    ((z j).2-(cf31ARRTWClusterCenter31 S z).2)^2
  ring

private theorem cf31ARRTWClusterShape_bar31 {J : Type*} (S : Finset J)
    (z : J → ℝ × ℝ) (j : J) :
    cf31ARRTWClusterShape31 S (fun i => bar (z i)) j = bar (cf31ARRTWClusterShape31 S z j) := by
  unfold cf31ARRTWClusterShape31
  rw [cf31ARRTWClusterRadius_bar31, cf31ARRTWClusterCenter_bar31]
  apply Prod.ext
  · rfl
  · let r := (cf31ARRTWClusterRadius31 S z)⁻¹
    change r*(-(z j).2-(-(cf31ARRTWClusterCenter31 S z).2)) =
      -(r*((z j).2-(cf31ARRTWClusterCenter31 S z).2))
    ring

theorem cf31ARRTWOpenCluster_conjugate31 (U : CFConfPlus31 ℝ b n)
    (S : Finset (CFDoubleLabels31 b n)) :
    let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
    let z := cf31DoubleOpenPoint U
    cf31ARRTWClusterCenter31 (S.map f) z = bar (cf31ARRTWClusterCenter31 S z) ∧
      cf31ARRTWClusterRadius31 (S.map f) z = cf31ARRTWClusterRadius31 S z := by
  intro f z
  have h : (fun j => z (f j)) = fun j => bar (z j) := by
    funext j
    exact cf31ARRTWDoubledConjugate_open31 U j
  constructor
  · rw [cf31ARRTWClusterCenter_map31, h]
    exact cf31ARRTWClusterCenter_bar31 S z
  · rw [cf31ARRTWClusterRadius_map31, h]
    exact cf31ARRTWClusterRadius_bar31 S z

/-- Inside the actual all-subset ellipsoid product, the reflected factor
has the conjugate coordinate at each corresponding label, with no
exchange of its first and second evaluation slots. -/
theorem cf31ARRTWOpenEllipsoid_conjugate31 (U : CFConfPlus31 ℝ b n)
    (S : CF31ARRTWRetainedSubset31 b n) (j : ↥S.val) :
    let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
    (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWRetainedImage31 f S)).val
      ⟨f j.val, Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩ =
      bar ((cf31ARRTWOpenEllipsoid31 U S).val j) := by
  intro f
  let V := cf31ARRTWOpenCentred U
  let z := cf31DoubleOpenPoint V
  rw [cf31ARRTWOpenEllipsoid_at31, cf31ARRTWOpenEllipsoid_at31]
  change cf31ARRTWClusterShape31 (S.val.map f) z (f j.val) =
    bar (cf31ARRTWClusterShape31 S.val z j.val)
  rw [cf31ARRTWClusterShape_map31]
  have h : (fun i => z (f i)) = fun i => bar (z i) := by
    funext i
    exact cf31ARRTWDoubledConjugate_open31 V i
  rw [h]
  exact cf31ARRTWClusterShape_bar31 S.val z j.val

#print axioms cf31ARRTWDoubledConjugate_open31
#print axioms cf31ARRTWOpenCluster_conjugate31
#print axioms cf31ARRTWOpenEllipsoid_conjugate31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
