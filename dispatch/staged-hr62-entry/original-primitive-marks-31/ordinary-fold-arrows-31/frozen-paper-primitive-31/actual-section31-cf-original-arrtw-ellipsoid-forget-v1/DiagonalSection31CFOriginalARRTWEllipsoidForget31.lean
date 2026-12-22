import HigherReconstruction.DiagonalSection31CFOriginalARRTWAllSubsetEllipsoid31
import Batteries.Tactic.OpenPrivate

/-! Required compatibility of the same retained labels in the
ARRTW subset-ellipsoid product. On the ordered native open object,
a factor of the forgotten configuration is exactly the image
factor of the original, without a new order or graph angle. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped BigOperators
open private cf31ARRTWClusterShape_affine31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWNestedOverlap31

variable {J J' : Type*}

private theorem cf31ARRTWClusterCenter_map31 (S : Finset J) (σ : J ↪ J') (z : J' → ℝ × ℝ) :
    cf31ARRTWClusterCenter31 (S.map σ) z = cf31ARRTWClusterCenter31 S (fun j => z (σ j)) := by
  simp only [cf31ARRTWClusterCenter31, Finset.sum_map, Finset.card_map]

private theorem cf31ARRTWClusterRadius_map31 (S : Finset J) (σ : J ↪ J') (z : J' → ℝ × ℝ) :
    cf31ARRTWClusterRadius31 (S.map σ) z = cf31ARRTWClusterRadius31 S (fun j => z (σ j)) := by
  unfold cf31ARRTWClusterRadius31 cf31ARRTWClusterMoment31
  rw [Finset.sum_map, cf31ARRTWClusterCenter_map31]

theorem cf31ARRTWClusterShape_map31 (S : Finset J) (σ : J ↪ J') (z : J' → ℝ × ℝ) (j : J) :
    cf31ARRTWClusterShape31 (S.map σ) z (σ j) =
      cf31ARRTWClusterShape31 S (fun j => z (σ j)) j := by
  unfold cf31ARRTWClusterShape31
  rw [cf31ARRTWClusterCenter_map31, cf31ARRTWClusterRadius_map31]

private theorem cf31ARRTWOpenClusterToRaw31 {b m : ℕ} (U : CFConfPlus31 ℝ b m)
    (S : Finset (CFDoubleLabels31 b m)) (hS : S.Nonempty) (j : CFDoubleLabels31 b m) :
    cf31ARRTWClusterShape31 S (cf31DoubleOpenPoint (cf31ARRTWOpenCentred U)) j =
      cf31ARRTWClusterShape31 S (cf31DoubleOpenPoint U) j := by
  let q := cf31ARRTWOpenScale U
  let a : ℝ × ℝ := (-(q * cf31ARRTWOpenMean U), 0)
  have hq : 0 < q := inv_pos.mpr (Real.sqrt_pos.mpr (cf31ARRTWOpenSqMoment_pos31 U))
  have he : cf31DoubleOpenPoint (cf31ARRTWOpenCentred U) =
      fun p => a + q • cf31DoubleOpenPoint U p := by
    funext p
    rw [cf31ARRTWOpenCentred_point31]
    apply Prod.ext
    · change q*((cf31DoubleOpenPoint U p).1-cf31ARRTWOpenMean U) =
        -(q*cf31ARRTWOpenMean U)+q*(cf31DoubleOpenPoint U p).1
      ring
    · change q*(cf31DoubleOpenPoint U p).2 = 0+q*(cf31DoubleOpenPoint U p).2
      exact (zero_add _).symm
  rw [he]
  exact cf31ARRTWClusterShape_affine31 S (cf31DoubleOpenPoint U) a q hS hq j

def cf31ARRTWRetainedImage31 {b m c n : ℕ}
    (σ : CFDoubleLabels31 c n ↪ CFDoubleLabels31 b m)
    (S : CF31ARRTWRetainedSubset31 c n) : CF31ARRTWRetainedSubset31 b m :=
  ⟨S.val.map σ, by
    rw [Finset.card_map]
    exact S.property⟩

theorem cf31ARRTWOpenEllipsoid_forget_read31 {b m c n : ℕ}
    (U : CFConfPlus31 ℝ b m) (V : CFConfPlus31 ℝ c n)
    (σ : CFDoubleLabels31 c n ↪ CFDoubleLabels31 b m)
    (h : ∀ j, cf31DoubleOpenPoint V j = cf31DoubleOpenPoint U (σ j))
    (S : CF31ARRTWRetainedSubset31 c n) (j : ↥S.val) :
    (cf31ARRTWOpenEllipsoid31 V S).val j =
      (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWRetainedImage31 σ S)).val
        ⟨σ j.val, Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩ := by
  have hS : S.val.Nonempty := ⟨j.val, j.property⟩
  have hσ : (S.val.map σ).Nonempty :=
    ⟨σ j.val, Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩
  rw [cf31ARRTWOpenEllipsoid_at31, cf31ARRTWOpenEllipsoid_at31]
  change cf31ARRTWClusterShape31 S.val (cf31DoubleOpenPoint (cf31ARRTWOpenCentred V)) j.val =
    cf31ARRTWClusterShape31 (S.val.map σ) (cf31DoubleOpenPoint (cf31ARRTWOpenCentred U)) (σ j.val)
  rw [cf31ARRTWOpenClusterToRaw31 V S.val hS,
    cf31ARRTWOpenClusterToRaw31 U (S.val.map σ) hσ, cf31ARRTWClusterShape_map31]
  exact congrArg (fun z => cf31ARRTWClusterShape31 S.val z j.val) (funext h)

theorem cf31ARRTWOpenEllipsoid_forgetAerial31 {b m : ℕ} (G : Graph b m) (e : Slot b m)
    (j : Fin (b+1)) (h : G.dst e = Sum.inl j) (U : CFConfPlus31 ℝ b m)
    (S : CF31ARRTWRetainedSubset31 1 0) (a : ↥S.val) :
    let σ : CFDoubleLabels31 1 0 ↪ CFDoubleLabels31 b m :=
      ⟨cf31DoubleAerialOpenLabels G e j, cf31DoubleAerialOpenLabels_injective G e j h⟩
    (cf31ARRTWOpenEllipsoid31 (cf31ForgetAerialConfig G e j h U) S).val a =
      (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWRetainedImage31 σ S)).val
        ⟨σ a.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩ := by
  intro σ
  exact cf31ARRTWOpenEllipsoid_forget_read31 U (cf31ForgetAerialConfig G e j h U) σ
    (cf31DoubleAerialOpenPoint_read G e j h U) S a

theorem cf31ARRTWOpenEllipsoid_forgetGround31 {b m : ℕ} (G : Graph b m) (e : Slot b m)
    (j : Fin m) (U : CFConfPlus31 ℝ b m)
    (S : CF31ARRTWRetainedSubset31 0 1) (a : ↥S.val) :
    let σ : CFDoubleLabels31 0 1 ↪ CFDoubleLabels31 b m :=
      ⟨cf31DoubleGroundOpenLabels G e j, cf31DoubleGroundOpenLabels_injective G e j⟩
    (cf31ARRTWOpenEllipsoid31 (cf31ForgetGroundConfig G e j U) S).val a =
      (cf31ARRTWOpenEllipsoid31 U (cf31ARRTWRetainedImage31 σ S)).val
        ⟨σ a.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩ := by
  intro σ
  exact cf31ARRTWOpenEllipsoid_forget_read31 U (cf31ForgetGroundConfig G e j U) σ
    (cf31DoubleGroundOpenPoint_read G e j U) S a

#print axioms cf31ARRTWClusterShape_map31
#print axioms cf31ARRTWOpenEllipsoid_forget_read31
#print axioms cf31ARRTWOpenEllipsoid_forgetAerial31
#print axioms cf31ARRTWOpenEllipsoid_forgetGround31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
