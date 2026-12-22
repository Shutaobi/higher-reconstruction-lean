import HigherReconstruction.HRMarkedCFOriginalS2ParentClusterProduct31

/-! The genuine expanded parent product equals the actual unsigned
inner/outer branch: a singleton block at each old survivor and the
whole ordered incoming cluster at precisely the original marked
ground. This deliberately precedes the Koszul permutation and edge
operator signs. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1600000

theorem cfOriginalS2FlatMapProduct31 {A B M : Type*} [Monoid M]
    (l : List A) (g : A → List B) (f : B → M) :
    ((l.flatMap g).map f).prod = (l.map (fun a => ((g a).map f).prod)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons,ih]

def cfOriginalS2UnsignedBranchAt31 (P : Palette k I)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I)
    (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (x : Inputs (CFOriginalS2InnerVertex31 F) k I)
    (y : Inputs (CFOriginalS2OuterVertex31 F) k I) (v : CFOriginalS2OuterVertex31 F) : Exterior k I :=
  let e := (finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)).symm
  let rs := cfOriginalS2OutsideMarkColours31 F L h co
  let p := (cfOriginalS2OutsideColourChoicesEquiv31 F L h co).symm u
  if v=(.inr (cfOriginalS2MarkedGround31 F L) : CFOriginalS2OuterVertex31 F) then
    cfActualUnsignedRefillPath31 P rs p
      (cfActualFactorTargetRead31 P (cfActualInnerFactor31 F L h).factor ci x ∘ e)
  else cfActualFactorTargetRead31 P (cfActualOutsideFactor31 F L h).factor co y v

theorem cfOriginalS2ParentExpandedBlock31 (P : Palette k I)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I)
    (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (x : Inputs (CFOriginalS2InnerVertex31 F) k I)
    (y : Inputs (CFOriginalS2OuterVertex31 F) k I) (v : CFOriginalS2OuterVertex31 F) :
    ((cfOriginalS2ExpandedVertexBlock31 F L v).map
      (cfOriginalS2ParentFinalValue31 F L h P ci co u x y)).prod =
        cfOriginalS2UnsignedBranchAt31 F L h P ci co u x y v := by
  cases same : (cfOriginalS2OuterVertexEquiv31 F L) v with
  | none =>
    have hv := (cfOriginalS2OuterVertex_none31 F L v).mp same
    simp only [cfOriginalS2ExpandedVertexBlock31,same,cfOriginalS2UnsignedBranchAt31,if_pos hv]
    exact cfOriginalS2ParentClusterProduct31 F L h P ci co u x y
  | some z =>
    have hv : v ≠ (.inr (cfOriginalS2MarkedGround31 F L) : CFOriginalS2OuterVertex31 F) := by
      intro he
      have hn := (cfOriginalS2OuterVertex_none31 F L v).mpr he
      exact Option.noConfusion (same.symm.trans hn)
    have hz : (cfOriginalS2OuterVertexEquiv31 F L).symm (some z) = v :=
      (congrArg (cfOriginalS2OuterVertexEquiv31 F L).symm same).symm.trans
        ((cfOriginalS2OuterVertexEquiv31 F L).symm_apply_apply v)
    simp only [cfOriginalS2ExpandedVertexBlock31,same,cfOriginalS2UnsignedBranchAt31,if_neg hv,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [cfOriginalS2ParentFinal_survivor31,hz]

theorem cfOriginalS2ParentExpandedProduct31 (P : Palette k I)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I)
    (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (x : Inputs (CFOriginalS2InnerVertex31 F) k I)
    (y : Inputs (CFOriginalS2OuterVertex31 F) k I) :
    ((cfOriginalS2ExpandedVertexOrder31 F L).map
      (cfOriginalS2ParentFinalValue31 F L h P ci co u x y)).prod =
      ((cfActualFactorVertices31 (b+1-F.aerials.card) (m-F.grounds.card+1)).map
        (cfOriginalS2UnsignedBranchAt31 F L h P ci co u x y)).prod := by
  rw [cfOriginalS2ExpandedVertexOrder31,cfOriginalS2FlatMapProduct31]
  apply congrArg List.prod
  apply List.map_congr_left
  intro v _
  exact cfOriginalS2ParentExpandedBlock31 F L h P ci co u x y v

#print axioms cfOriginalS2FlatMapProduct31
#print axioms cfOriginalS2ParentExpandedBlock31
#print axioms cfOriginalS2ParentExpandedProduct31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
