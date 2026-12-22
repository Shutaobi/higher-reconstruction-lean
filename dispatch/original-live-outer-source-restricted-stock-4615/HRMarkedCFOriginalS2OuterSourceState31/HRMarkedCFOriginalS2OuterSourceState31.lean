import HigherReconstruction.HRMarkedCFOriginalS2InnerChildState31

/-! Restriction of the true parent stock to the same outer aerial
labels. An actual refilled outside arrow spends its true old
source, and preserves the exhausted inside stock. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type}
set_option maxHeartbeats 1500000

def cfOriginalS2OuterStock31 (s : Axis b I → ℕ) : Fin (b+1-F.aerials.card) × Option I → ℕ :=
  fun z => s ((L.oa z.1).val,z.2)

theorem cfOriginalS2OuterSource_refilled31 (u : CFOriginalS2RefillSelection31 F L h)
    (i : CFOriginalS2OutsideAxis31 F L h) :
    (cfOriginalS2RefillOutsideArc31 F L h i (u i)).1 =
      (L.oa (((cfActualOutsideFactor31 F L h).factor.edge i).1)).val := by
  have S := cfOriginalS2RefilledAxis_source31 F L h u (.inr i)
  change (cfOriginalS2RefillOutsideArc31 F L h i (u i)).1 = ((cfRealActualAxes31 F L h) (.inr i)).val.1 at S
  exact S.trans (cfOriginalS2OutsideSource31 F L h i)

variable [DecidableEq I]

theorem cfOriginalS2OuterStock_step31 (u : CFOriginalS2RefillSelection31 F L h)
    (i : CFOriginalS2OutsideAxis31 F L h) (r : Option I) (s : Axis b I → ℕ) :
    cfOriginalS2OuterStock31 F L (remaining s ((cfOriginalS2RefillOutsideArc31 F L h i (u i)).1,r)) =
      remaining (cfOriginalS2OuterStock31 F L s) (((cfActualOutsideFactor31 F L h).factor.edge i).1,r) := by
  let a := cfOriginalS2RefillOutsideArc31 F L h i (u i)
  let j := ((cfActualOutsideFactor31 F L h).factor.edge i).1
  have H : a.1 = (L.oa j).val := cfOriginalS2OuterSource_refilled31 F L h u i
  funext v
  change (remaining s (a.1,r)) ((L.oa v.1).val,v.2) =
    remaining (cfOriginalS2OuterStock31 F L s) (j,r) v
  by_cases he : v=(j,r)
  · subst v
    simp [remaining,cfOriginalS2OuterStock31,H]
  · have hP : ((L.oa v.1).val,v.2) ≠ (a.1,r) := by
      intro q
      have hh : (L.oa v.1).val = (L.oa j).val := (congrArg Prod.fst q).trans H
      exact he (Prod.ext (L.oa.injective (Subtype.ext hh)) (congrArg (fun w : Axis b I => w.2) q))
    simp [remaining,cfOriginalS2OuterStock31,he,hP]

theorem cfOriginalS2OutsideSpend_innerZero31 (u : CFOriginalS2RefillSelection31 F L h)
    (i : CFOriginalS2OutsideAxis31 F L h) (r : Option I) (s : Axis b I → ℕ)
    (zero : ∀ j ∈ F.aerials, s (j,none)=0) (j : Fin (b+1)) (hj : j∈F.aerials) :
    (remaining s ((cfOriginalS2RefillOutsideArc31 F L h i (u i)).1,r)) (j,none) = 0 := by
  let a := cfOriginalS2RefillOutsideArc31 F L h i (u i)
  have hs : a.1 ∉ F.aerials := by
    change (cfOriginalS2RefillOutsideArc31 F L h i (u i)).1 ∉ F.aerials
    rw [cfOriginalS2OuterSource_refilled31 F L h u i]
    exact (L.oa (((cfActualOutsideFactor31 F L h).factor.edge i).1)).property
  have hn : (j,(none : Option I)) ≠ (a.1,r) := fun e => hs ((congrArg Prod.fst e) ▸ hj)
  change remaining s (a.1,r) (j,none) = 0
  rw [remaining,if_neg hn,zero j hj]

#print axioms cfOriginalS2OuterSource_refilled31
#print axioms cfOriginalS2OuterStock_step31
#print axioms cfOriginalS2OutsideSpend_innerZero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
