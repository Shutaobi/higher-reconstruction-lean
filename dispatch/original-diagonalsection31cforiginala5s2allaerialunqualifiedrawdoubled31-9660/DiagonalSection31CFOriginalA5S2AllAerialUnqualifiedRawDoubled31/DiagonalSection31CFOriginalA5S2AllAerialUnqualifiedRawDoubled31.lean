import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedInsertionRows31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientRawDoubled31
import Batteries.Tactic.OpenPrivate

/-! No-Clean affine insertion is not a competing collar. Wherever
the old clean factor is defined, the actual old raw doubled
coordinate agrees with the graph-independent 3051 coordinate
at every signed radius and in the same first-aerial frame. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

open private cf31A5ZeroAirFactorGround31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialTwoGroundOuter31
open private cf31A5JointAirIndex31 cf31A5JointGroundIndex31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientRawDoubled31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

def cf31A5OriginalUnqualifiedRawDoubled31
    (z : CF31A5PositiveAmbient31 F) : CFDoubleLabels31 b m → ℝ × ℝ
  | .inl i => cf31A5OriginalUnqualifiedParentPoint31 F ha hAll z.1 z.2 (.inl i)
  | .inr (.inl i) => bar (cf31A5OriginalUnqualifiedParentPoint31 F ha hAll z.1 z.2 (.inl i))
  | .inr (.inr i) => ((cf31A5OriginalUnqualifiedParentPoint31 F ha hAll z.1 z.2 (.inr i)).1,0)

theorem cf31A5OriginalUnqualifiedRawDoubled_cleanRead31
    (h : F.Clean) (y : (cfRealNearOuter31 F h).X (K:=ℝ))
    (z : CF31A5PositiveAmbient31 F) :
    cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z =
      cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z := by
  let T := cfRealNearOuter31 F h
  have a0 : b+1-F.aerials.card = 0 := by
    rw [hAll,Finset.card_univ,Fintype.card_fin,Nat.sub_self]
  have hc : cfRealNearCenter31 F h y = ((cfRealExactGroundMark31 F).val : ℝ) :=
    (cf31A5ZeroAirFactorGround31 T y a0 (cfRealExactGroundMark31 F)).2
  have ha' (i : Fin (b+1)) : cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z (.inl i) =
      cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z (.inl i) := by
    change cf31A5OriginalUnqualifiedParentPoint31 F ha hAll z.1 z.2 (.inl i) =
      cfAffinePoint31 (cfRealNearCenter31 F h y) z.2 (aerial z.1 (cf31A5JointAirIndex31 F ha hAll i))
    rw [cf31A5OriginalUnqualifiedParentAir_read31 F ha hAll z.1 z.2 i,hc]
    rfl
  funext i
  rcases i with i | (i | i)
  · exact ha' i
  · exact congrArg bar (ha' i)
  · by_cases hi : i ∈ F.grounds
    · change ((cf31A5OriginalUnqualifiedParentPoint31 F ha hAll z.1 z.2 (.inr i)).1,0) =
        cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z (.inr (.inr i))
      rw [cf31A5OriginalUnqualifiedParentInsideGround_read31 F ha hAll z.1 z.2 i hi]
      simp only [cf31A5AllAerialAmbientRawDoubled31,dif_pos hi,hc]
      rfl
    · change ((cf31A5OriginalUnqualifiedParentPoint31 F ha hAll z.1 z.2 (.inr i)).1,0) =
        cf31A5AllAerialAmbientRawDoubled31 F h ha y hAll z (.inr (.inr i))
      rw [cf31A5OriginalUnqualifiedOutsideGround31 F ha hAll z.1 z.2 ⟨i,hi⟩]
      simp only [cf31A5AllAerialAmbientRawDoubled31,dif_neg hi]
      rw [(cf31A5ZeroAirFactorGround31 T y a0 (cfRealExactGroundOutside31 F ⟨i,hi⟩)).2]

#print axioms cf31A5OriginalUnqualifiedRawDoubled_cleanRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
