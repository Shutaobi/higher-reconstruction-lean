import HigherReconstruction.HRMarkedCFActualFactorPhaseGraphRead31
import HigherReconstruction.HRMarkedCFActualArcRankWordTransport31

/-! The whole genuine inside edge sequence contributes its original
child factor phase and the fixed preceding exterior total degree
once for each actual inner edge. No refilled target occurs in this
word, and no original outside degree is changed at its cut. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type} [DecidableEq I]
set_option maxHeartbeats 1850000

theorem cfOriginalS2InnerBeforeMark_step31 (i : CFOriginalS2InnerAxis31 F L h) (r : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) :
    let a := cfOriginalS2InnerParentArc31 F L h i
    cfOriginalS2BeforeMarkSum31 F L (total (remaining s (a.1,r)) (cfActualArcBody31 a r d)) =
      cfOriginalS2BeforeMarkSum31 F L (total s d) := by
  dsimp only
  apply cfOriginalS2BeforeMark_extOutside31
  intro v
  let a := cfOriginalS2InnerParentArc31 F L h i
  have ha : inside F.aerials F.grounds a.2 := (cfRealActualAxis_inside31 F L h i).2
  have hdst : a.2 ≠ v.val := fun e => v.property (e ▸ ha)
  have hd : cfActualArcBody31 a r d v.val = d v.val := by
    simp only [cfActualArcBody31,if_neg hdst,sub_zero]
  have hsrc : a.1 ∈ F.aerials := by
    change ((cfRealActualAxes31 F L h) (.inl i)).val.1 ∈ F.aerials
    rw [cfOriginalS2InnerSource31 F L h i]
    exact (L.ia (((cfActualInnerFactor31 F L h).factor.edge i).1)).property
  have hs : duals (remaining s (a.1,r)) v.val = duals s v.val := by
    rcases v with ⟨v,hv⟩
    cases v with
    | inl j =>
      change j∉F.aerials at hv
      have hne : (j,(none : Option I)) ≠ (a.1,r) := by
        intro e
        have hja : j = a.1 := congrArg Prod.fst e
        exact hv (hja.symm ▸ hsrc)
      change -(remaining s (a.1,r) (j,none):ℤ) = -(s (j,none):ℤ)
      rw [remaining,if_neg hne]
    | inr j => rfl
  change total (remaining s (a.1,r)) (cfActualArcBody31 a r d) v.val = total s d v.val
  simp only [total,hd,hs]

theorem cfOriginalS2InnerPhaseWord31 (c : CFOriginalS2InnerAxis31 F L h → Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (l : List (CFOriginalS2InnerAxis31 F L h)) :
    cfActualArcRankWordPhase31 (cfOriginalS2ExpandedAddress31 F L) s d
        (l.map (fun i => (cfOriginalS2InnerParentArc31 F L h i,c i))) =
      cfActualFactorPhaseWord31 (cfActualInnerFactor31 F L h).factor c
        (cfOriginalS2InnerStock31 F L s) (cfOriginalS2InnerBody31 F L d) l -
        (l.length:ℤ)*cfOriginalS2BeforeMarkSum31 F L (total s d) := by
  induction l generalizing s d with
  | nil => simp [cfActualArcRankWordPhase31,cfActualFactorPhaseWord31]
  | cons i l ih =>
    simp only [List.map_cons,cfActualArcRankWordPhase31,cfActualFactorPhaseWord31]
    rw [cfOriginalS2InnerOperatorPhase31,ih,cfOriginalS2InnerStock_step31,
      cfOriginalS2InnerBody_step31,cfOriginalS2InnerBeforeMark_step31,List.length_cons,Nat.cast_succ]
    ring

theorem cfOriginalS2InnerParentWord_phase31 (c : CFOriginalS2InnerAxis31 F L h → Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) :
    let T := (cfActualInnerFactor31 F L h).factor
    let l := cfActualFactorSlots31 T
    cfActualArcRankWordPhase31 (cfOriginalS2ExpandedAddress31 F L) s d
        (cfOriginalS2InnerParentColouredWord31 F L h c) =
      cfActualFactorPhaseWord31 T c (cfOriginalS2InnerStock31 F L s) (cfOriginalS2InnerBody31 F L d) l -
        (l.length:ℤ)*cfOriginalS2BeforeMarkSum31 F L (total s d) :=
  cfOriginalS2InnerPhaseWord31 F L h c s d (cfActualFactorSlots31 (cfActualInnerFactor31 F L h).factor)

#print axioms cfOriginalS2InnerBeforeMark_step31
#print axioms cfOriginalS2InnerPhaseWord31
#print axioms cfOriginalS2InnerParentWord_phase31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
