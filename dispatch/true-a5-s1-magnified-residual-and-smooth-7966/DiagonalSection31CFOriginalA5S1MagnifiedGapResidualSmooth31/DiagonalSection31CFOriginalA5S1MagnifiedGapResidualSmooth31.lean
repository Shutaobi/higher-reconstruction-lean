import HigherReconstruction.DiagonalSection31CFOriginalA5S1MagnifiedGapResidual31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The residual vectors of the same S₁ chart are polynomial in the
literal scale, the child vector, and the existing outer coordinates.
The child vector can be restricted to the published circle chart;
a smooth parametrization of that real circle is applied as a separate
ordinary chart composition, not an independent compact atlas. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

private theorem cf31A5S1PairCollar_smoothCoordinates31 :
    ContDiff ℝ 1 (fun z : CFAerialPairCollarParameters31 b n => z.2.1) ∧
      ContDiff ℝ 1 (fun z : CFAerialPairCollarParameters31 b n => z.2.2) :=
  ⟨contDiff_fst.comp contDiff_snd, contDiff_snd.comp contDiff_snd⟩

theorem cf31A5S1Pair_aerialResidualContDiff31 :
    ContDiff ℝ 1 (@cf31A5S1DirectResidual31 b n) ∧
      ContDiff ℝ 1 (@cf31A5S1ReflectedResidual31 b n) := by
  obtain ⟨r,u⟩ := @cf31A5S1PairCollar_smoothCoordinates31 b n
  have u₁ : ContDiff ℝ 1 (fun z : CFAerialPairCollarParameters31 b n => z.2.2.1) :=
    contDiff_fst.comp u
  have u₂ : ContDiff ℝ 1 (fun z : CFAerialPairCollarParameters31 b n => z.2.2.2) :=
    contDiff_snd.comp u
  exact ⟨u.neg, (r.neg.mul u₁).prodMk (contDiff_const.add (r.mul u₂)).neg⟩

theorem cf31A5S1Pair_groundResidualContDiff31 (j : Fin n) :
    ContDiff ℝ 1 (cf31A5S1GroundDirectResidual31 (b:=b) j) ∧
      ContDiff ℝ 1 (cf31A5S1GroundReflectedResidual31 (b:=b) j) := by
  obtain ⟨r,u⟩ := @cf31A5S1PairCollar_smoothCoordinates31 b n
  have u₁ : ContDiff ℝ 1 (fun z : CFAerialPairCollarParameters31 b n => z.2.2.1) :=
    contDiff_fst.comp u
  have u₂ : ContDiff ℝ 1 (fun z : CFAerialPairCollarParameters31 b n => z.2.2.2) :=
    contDiff_snd.comp u
  have q : ContDiff ℝ 1 (fun z : CFAerialPairCollarParameters31 b n => z.1 (.inr j)) :=
    (contDiff_apply ℝ ℝ (.inr j : Slot b n)).comp contDiff_fst
  have s := (r.mul u₁).sub q
  have t : ContDiff ℝ 1 (fun z : CFAerialPairCollarParameters31 b n => 1 + z.2.1 * z.2.2.2) :=
    contDiff_const.add (r.mul u₂)
  exact ⟨s.prodMk t, s.prodMk t.neg⟩

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1Pair_aerialResidualContDiff31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1Pair_groundResidualContDiff31
