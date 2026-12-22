import HigherReconstruction.HRMarkedCFOriginalS2SourcePartition31
import HigherReconstruction.HRMarkedCFActualFactorOccurrences31

/-! The original occurrence multiplier is exactly the product of
the two actual factor occurrence multipliers. In particular repetitions
of one exterior colour require no hidden factorial factor at a collapsed
ground. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Classical
variable {I : Type} [Fintype I] {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1450000

def cfOriginalS2ParentOccurrences31 (c : ↥G.arcs → Option I) : ℕ :=
  ∏ q : Fin (b+1), ∏ r : Option I, (Fintype.card (CFOriginalS2ParentColourFibre31 c r q)).factorial

theorem cfOriginalS2Occurrences_split31 (c : ↥G.arcs → Option I) :
    let cc := (cfOriginalS2ColourSplit31 F L h I) c
    cfOriginalS2ParentOccurrences31 c =
        cfActualFactorOccurrences31 (cfActualInnerFactor31 F L h).factor cc.1 *
        cfActualFactorOccurrences31 (cfActualOutsideFactor31 F L h).factor cc.2 := by
  let z := fun q : Fin (b+1) => ∏ r : Option I,
    (Fintype.card (CFOriginalS2ParentColourFibre31 c r q)).factorial
  dsimp only
  change (∏ q, z q) = _
  rw [← Equiv.prod_comp (cfOriginalS2Sources31 F L) z,Fintype.prod_sum_type]
  unfold cfActualFactorOccurrences31
  congr 1
  · refine Finset.prod_congr rfl (fun q _ => ?_)
    refine Finset.prod_congr rfl (fun r _ => ?_)
    exact congrArg Nat.factorial (Fintype.card_congr (cfOriginalS2InnerColourFibre_equiv31 F L h c r q).symm)
  · refine Finset.prod_congr rfl (fun q _ => ?_)
    refine Finset.prod_congr rfl (fun r _ => ?_)
    exact congrArg Nat.factorial (Fintype.card_congr (cfOriginalS2OutsideColourFibre_equiv31 F L h c r q).symm)

#print axioms cfOriginalS2Occurrences_split31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
