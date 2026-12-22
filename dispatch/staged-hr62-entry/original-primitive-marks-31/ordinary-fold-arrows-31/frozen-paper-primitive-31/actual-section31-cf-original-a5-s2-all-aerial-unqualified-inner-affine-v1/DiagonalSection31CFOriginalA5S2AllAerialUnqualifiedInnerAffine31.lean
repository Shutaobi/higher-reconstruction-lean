import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedRawDoubled31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedChildOpenRead31
import Batteries.Tactic.OpenPrivate

/-! The signed 3051 collar restriction to each wholly retained
inner subset is the positive-affine chart's original doubled subset,
with the same real centre and one signed radius. Only when the radius
is positive do we cancel it in a normalized ellipsoid. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

open private cf31ARRTWClusterShape_affine31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWNestedOverlap31
open private cf31ARRTWActualScaleToSubtype31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedChildOpenRead31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)
variable (S : CF31ARRTWRetainedSubset31 b m)
variable (hS : ∀ i ∈ S.val, cf31A5AllAerialCollarClusterLabel31 F i)

theorem cf31A5AllAerialUnqualifiedInnerDoubled_affine31
    (z : CF31A5PositiveAmbient31 F) (i : ↥S.val) :
    cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z i.val =
      (((cfRealExactGroundMark31 F).val : ℝ),(0:ℝ)) + z.2 •
        cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS z.1 i := by
  let c : ℝ := (cfRealExactGroundMark31 F).val
  rcases i with ⟨i,hi⟩
  rcases i with i | (i | i)
  · let u := aerial z.1 (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll i)
    change cf31A5OriginalUnqualifiedParentPoint31 F ha hAll z.1 z.2 (.inl i) =
      (c,0) + z.2 • u
    rw [cf31A5OriginalUnqualifiedParentAir_read31 F ha hAll z.1 z.2 i]
    change (c+z.2*u.1,z.2*u.2) = (c+z.2*u.1,0+z.2*u.2)
    exact Prod.ext rfl (zero_add _).symm
  · let u := aerial z.1 (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll i)
    change bar (cf31A5OriginalUnqualifiedParentPoint31 F ha hAll z.1 z.2 (.inl i)) =
      (c,0) + z.2 • bar u
    rw [cf31A5OriginalUnqualifiedParentAir_read31 F ha hAll z.1 z.2 i]
    change (c+z.2*u.1,-(z.2*u.2)) = (c+z.2*u.1,0+z.2*(-u.2))
    exact Prod.ext rfl (by rw [zero_add,mul_neg])
  · have hI : i ∈ F.grounds := hS (.inr (.inr i)) hi
    let t := z.1 (.inr ((cfActualRealFaceLabels31 F).ig.symm ⟨i,hI⟩))
    change ((cf31A5OriginalUnqualifiedParentPoint31 F ha hAll z.1 z.2 (.inr i)).1,0) =
      (c,0) + z.2 • (t,0)
    rw [cf31A5OriginalUnqualifiedParentInsideGround_read31 F ha hAll z.1 z.2 i hI]
    change (c+z.2*t,(0:ℝ)) = (c+z.2*t,0+z.2*0)
    exact Prod.ext rfl (by simp only [mul_zero,add_zero])

theorem cf31A5AllAerialUnqualifiedInnerShape_ofPositiveRaw31
    (z : CF31A5PositiveAmbient31 F) (hr : 0 < z.2) (i : ↥S.val) :
    cf31ARRTWClusterShape31 S.val (cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z) i.val =
      cf31ARRTWClusterShape31 Finset.univ
        (cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS z.1) i := by
  let v := cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z
  let u := cf31A5AllAerialAmbientInnerDoubled31 F ha hAll S hS z.1
  let c : ℝ × ℝ := (((cfRealExactGroundMark31 F).val : ℝ),(0:ℝ))
  let T : Finset ↥S.val := Finset.univ
  have eq : (fun j : ↥S.val => v j.val) = (fun j => c+z.2 • u j) := by
    funext j
    exact cf31A5AllAerialUnqualifiedInnerDoubled_affine31 F ha hAll S hS z j
  calc
    _ = cf31ARRTWClusterShape31 T (fun j : ↥S.val => v j.val) i :=
      (cf31ARRTWActualScaleToSubtype31 S v i).symm
    _ = cf31ARRTWClusterShape31 T u i := by
      rw [eq]
      exact cf31ARRTWClusterShape_affine31 T u c z.2 ⟨i,Finset.mem_univ _⟩ hr i

#print axioms cf31A5AllAerialUnqualifiedInnerDoubled_affine31
#print axioms cf31A5AllAerialUnqualifiedInnerShape_ofPositiveRaw31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
