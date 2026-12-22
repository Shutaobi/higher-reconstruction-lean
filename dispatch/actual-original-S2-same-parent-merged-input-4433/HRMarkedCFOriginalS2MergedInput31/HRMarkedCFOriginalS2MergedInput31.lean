import HigherReconstruction.HRMarkedCFOriginalS2VertexPartition31

/-! The original parent tensor reads the actual inside inputs and the
actual surviving outside inputs. The outside marked input is not
used as a parent vertex: it is replaced by the inside cluster. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)

def cfOriginalS2MergedInput31 {V : Type*}
    (x : CFOriginalS2InnerVertex31 F → V) (y : CFOriginalS2OuterVertex31 F → V) (v : Vertex b m) : V :=
  if hv : inside F.aerials F.grounds v then
    x ((cfOriginalS2InnerVertexEquiv31 F L).symm ⟨v,hv⟩)
  else y ((cfOriginalS2OuterVertexEquiv31 F L).symm (some ⟨v,hv⟩))

theorem cfOriginalS2MergedInput_inside31 {V : Type*}
    (x : CFOriginalS2InnerVertex31 F → V) (y : CFOriginalS2OuterVertex31 F → V)
    (v : CFOriginalS2InnerVertex31 F) :
    cfOriginalS2MergedInput31 F L x y ((cfOriginalS2InnerVertexEquiv31 F L) v).val = x v := by
  let q := cfOriginalS2InnerVertexEquiv31 F L
  have hv : inside F.aerials F.grounds (q v).val := (q v).property
  rw [cfOriginalS2MergedInput31,dif_pos hv]
  exact congrArg x (q.symm_apply_apply v)

theorem cfOriginalS2MergedInput_survivor31 {V : Type*}
    (x : CFOriginalS2InnerVertex31 F → V) (y : CFOriginalS2OuterVertex31 F → V)
    (v : CFOriginalS2OutsideVertex31 F) :
    cfOriginalS2MergedInput31 F L x y v.val =
      y ((cfOriginalS2OuterVertexEquiv31 F L).symm (some v)) := by
  rw [cfOriginalS2MergedInput31,dif_neg v.property]

theorem cfOriginalS2ClusterFin_eqInner31 (i : Fin (F.aerials.card+F.grounds.card)) :
    (cfOriginalS2ClusterFin31 F L) i =
      (cfOriginalS2InnerVertexEquiv31 F L)
        ((finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)).symm i) := rfl

#print axioms cfOriginalS2MergedInput_inside31
#print axioms cfOriginalS2MergedInput_survivor31
#print axioms cfOriginalS2ClusterFin_eqInner31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
