import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedPositiveConfig31
import HigherReconstruction.DiagonalSection31CFOriginalFirstAerialChartOpen31
import Mathlib.Topology.Order.OrderClosed

/-! A genuine signed ambient neighborhood of the original
all-aerial S₂ insertion exists without cleansing the graph.
Use precisely the old inner positivity/order and the true
strict cross-block gaps; at a zero normal they are strict by
the original outside/mark ordering. The nonnegative half is
reserved for the compact collar, and its inward part gives
the original ordered open product. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)

def cf31A5OriginalUnqualifiedGapOpen31 : Set (CF31A5PositiveAmbient31 F) :=
  (Prod.fst ⁻¹' actualRealChartDomain31 (F.aerials.card-1) F.grounds.card) ∩
    {z | cf31A5OriginalUnqualifiedCrossGaps31 F z}

theorem cf31A5OriginalUnqualifiedGapOpen_isOpen31 :
    IsOpen (cf31A5OriginalUnqualifiedGapOpen31 F) := by
  let W := CF31A5PositiveAmbient31 F
  let J := {j : Fin m // j ∉ F.grounds}
  let L := Fin F.grounds.card × {j : J // j.val.val < F.before}
  let R := Fin F.grounds.card × {j : J // F.before+F.grounds.card ≤ j.val.val}
  let q : ℝ := (cfRealExactGroundMark31 F).val
  let p (j : J) : ℝ := (cfRealExactGroundOutside31 F j).val
  let s (i : Fin F.grounds.card) (z : W) := q+z.2*z.1 (.inr i)
  have hs (i : Fin F.grounds.card) : Continuous (s i) :=
    continuous_const.add (continuous_snd.mul
      ((continuous_apply (.inr i : Slot (F.aerials.card-1) F.grounds.card)).comp continuous_fst))
  let S (ij : L) : Set W := {z | p ij.2.val < s ij.1 z}
  let T (ij : R) : Set W := {z | s ij.1 z < p ij.2.val}
  have hS (ij : L) : IsOpen (S ij) := isOpen_lt continuous_const (hs ij.1)
  have hT (ij : R) : IsOpen (T ij) := isOpen_lt (hs ij.1) continuous_const
  have e : {z : W | cf31A5OriginalUnqualifiedCrossGaps31 F z} =
      (⋂ ij : L, S ij) ∩ (⋂ ij : R, T ij) := by
    ext z
    constructor
    · rintro ⟨hl,hr⟩
      exact ⟨Set.mem_iInter.mpr (fun ij => hl ij.1 ij.2.val ij.2.property),
        Set.mem_iInter.mpr (fun ij => hr ij.1 ij.2.val ij.2.property)⟩
    · rintro ⟨hl,hr⟩
      exact ⟨fun i j hj => Set.mem_iInter.mp hl (i,⟨j,hj⟩),
        fun i j hj => Set.mem_iInter.mp hr (i,⟨j,hj⟩)⟩
  unfold cf31A5OriginalUnqualifiedGapOpen31
  rw [e]
  exact ((cf31ActualRealChartDomain_isOpen31 (F.aerials.card-1) F.grounds.card).preimage
    continuous_fst).inter ((isOpen_iInter_of_finite hS).inter (isOpen_iInter_of_finite hT))

theorem cf31A5OriginalUnqualifiedGapOpen_zero31
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) :
    (x.val,0) ∈ cf31A5OriginalUnqualifiedGapOpen31 F :=
  ⟨x.property,cf31A5OriginalUnqualifiedCrossGaps_zero31 F x.val⟩

def cf31A5OriginalUnqualifiedInwardConfig31
    (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)
    (z : cf31A5OriginalUnqualifiedGapOpen31 F) (hr : 0 < z.val.2) : CFConfPlus31 ℝ b m :=
  cf31A5OriginalUnqualifiedPositiveConfig31 F ha hAll ⟨z.val.1,z.property.1⟩ z.val.2 hr z.property.2

#print axioms cf31A5OriginalUnqualifiedGapOpen_isOpen31
#print axioms cf31A5OriginalUnqualifiedGapOpen_zero31
#print axioms cf31A5OriginalUnqualifiedInwardConfig31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
