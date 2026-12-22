import HigherReconstruction.HRMarkedCFOriginalS2LiveInnerCut31
import HigherReconstruction.HRMarkedCFActualArcRankDegree31

/-! Read the state of the *same* actual inner factor from the parent:
the restricted source stock, coefficient degree, and true update
come from the original inside labels. This includes the original
ground-only factor without creating a fake graph. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type}
set_option maxHeartbeats 1500000

def cfActualFactorTotalDegree31 {a n : ℕ} (s : Fin a × Option I → ℕ)
    (d : Fin a ⊕ Fin n → ℤ) (v : Fin a ⊕ Fin n) : ℤ :=
  d v + Sum.elim (fun i => -(s (i,none):ℤ)) (fun _ => 0) v

def cfOriginalS2InnerStock31 (s : Axis b I → ℕ) : Fin F.aerials.card × Option I → ℕ :=
  fun z => s ((L.ia z.1).val,z.2)

def cfOriginalS2InnerBody31 (d : Vertex b m → ℤ) : CFOriginalS2InnerVertex31 F → ℤ :=
  fun v => d ((cfOriginalS2InnerVertexEquiv31 F L) v).val

def cfOriginalS2InnerParentArc31 (i : CFOriginalS2InnerAxis31 F L h) : Arc b m :=
  ((cfRealActualAxes31 F L h) (.inl i)).val

theorem cfOriginalS2InnerVertex_aerial31 (i : Fin F.aerials.card) :
    ((cfOriginalS2InnerVertexEquiv31 F L) (.inl i)).val = Sum.inl (L.ia i).val := rfl

theorem cfOriginalS2InnerTotal_read31 (s : Axis b I → ℕ) (d : Vertex b m → ℤ) :
    (fun v : CFOriginalS2InnerVertex31 F => total s d ((cfOriginalS2InnerVertexEquiv31 F L) v).val) =
    cfActualFactorTotalDegree31 (cfOriginalS2InnerStock31 F L s) (cfOriginalS2InnerBody31 F L d) := by
  funext v
  cases v <;> rfl

theorem cfOriginalS2InnerBody_step31 (i : CFOriginalS2InnerAxis31 F L h) (r : Option I) (d : Vertex b m → ℤ) :
    cfOriginalS2InnerBody31 F L (cfActualArcBody31 (cfOriginalS2InnerParentArc31 F L h i) r d) =
      cfActualRankDebit31 (cfOriginalS2InnerBody31 F L d) ((cfActualInnerFactor31 F L h).factor.edge i).2 (axisDegree r) := by
  funext v
  let a := cfOriginalS2InnerParentArc31 F L h i
  let E := cfOriginalS2InnerVertexEquiv31 F L
  let t := ((cfActualInnerFactor31 F L h).factor.edge i).2
  have H : a.2 = (E v).val ↔ t=v := cfOriginalS2InnerTarget_eq31 F L h i v
  simp only [cfOriginalS2InnerBody31,cfActualArcBody31,cfActualRankDebit31]
  by_cases he : v=t
  · have hE : a.2=(E v).val := H.mpr he.symm
    rw [if_pos he,if_pos hE]
  · have hE : a.2≠(E v).val := fun e => he (H.mp e).symm
    rw [if_neg he,if_neg hE]

variable [DecidableEq I]

theorem cfOriginalS2InnerStock_step31 (i : CFOriginalS2InnerAxis31 F L h) (r : Option I) (s : Axis b I → ℕ) :
    cfOriginalS2InnerStock31 F L (remaining s ((cfOriginalS2InnerParentArc31 F L h i).1,r)) =
      remaining (cfOriginalS2InnerStock31 F L s) (((cfActualInnerFactor31 F L h).factor.edge i).1,r) := by
  let a := cfOriginalS2InnerParentArc31 F L h i
  let j := ((cfActualInnerFactor31 F L h).factor.edge i).1
  have H : a.1 = (L.ia j).val := cfOriginalS2InnerSource31 F L h i
  funext v
  change (remaining s (a.1,r)) ((L.ia v.1).val,v.2) =
    remaining (cfOriginalS2InnerStock31 F L s) (j,r) v
  by_cases he : v=(j,r)
  · subst v
    simp [remaining,cfOriginalS2InnerStock31,H]
  · have hP : ((L.ia v.1).val,v.2) ≠ (a.1,r) := by
      intro q
      have hh : (L.ia v.1).val = (L.ia j).val := (congrArg Prod.fst q).trans H
      exact he (Prod.ext (L.ia.injective (Subtype.ext hh)) (congrArg (fun w : Axis b I => w.2) q))
    simp [remaining,cfOriginalS2InnerStock31,he,hP]

#print axioms cfOriginalS2InnerVertex_aerial31
#print axioms cfOriginalS2InnerTotal_read31
#print axioms cfOriginalS2InnerBody_step31
#print axioms cfOriginalS2InnerStock_step31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
