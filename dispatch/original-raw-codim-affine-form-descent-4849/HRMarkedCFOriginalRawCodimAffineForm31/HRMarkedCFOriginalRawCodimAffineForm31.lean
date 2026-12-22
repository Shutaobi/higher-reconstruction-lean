import HigherReconstruction.HRMarkedCFOriginalAffineTangent31
import HigherReconstruction.HRMarkedCFAffineRows31
import HigherReconstruction.HRMarkedCFAffineDomain31
import HigherReconstruction.HRMarkedCFOriginalCodimWedgeOrderedMatrix31

/-! The literal raw codimension graph form on arbitrary raw tangent
directions is the pullback of the original ordered wedge on the
positive-affine quotient, not just the top-graph weight. Same graph
edges and same moving affine anchor on every direction are kept. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Star.FaceCensus
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {b m : ℕ}
set_option maxHeartbeats 1650000

def cfOriginalRawConfPoint31 (U : CFConfPlus31 K b m) : Vertex b m → K × K
  | .inl i => U.air i
  | .inr i => (U.real i,0)

theorem cfOriginalRawConfPoint_restore31 (U : CFConfPlus31 K b m) (j : Vertex b m) :
    cfAffinePoint31 (U.air 0).1 (U.air 0).2 (point (cfNormalizeAffine31 U).val j) =
      cfOriginalRawConfPoint31 U j := by
  let p : CFPositiveAffine31 K := ⟨U.air 0,U.positive 0⟩
  have hr : cfRestoreAffine31 p (cfNormalizeAffine31 U) = U :=
    (cfOriginalConfigAffineEquiv31 (K:=K) (b:=b) (m:=m)).symm_apply_apply U
  cases j with
  | inl j => exact congrArg (fun W : CFConfPlus31 K b m => W.air j) hr
  | inr j =>
    apply Prod.ext
    · exact congrArg (fun W : CFConfPlus31 K b m => W.real j) hr
    · change (U.air 0).2 * 0 = 0
      rw [mul_zero]

def cfOriginalRawCodimWedgeMatrix31 (G : Codim b m) (U : CFConfPlus31 K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (w : Fin G.arcs.card → CFOriginalRawTangent31 K b m) :
    Matrix (Fin G.arcs.card) (Fin G.arcs.card) K :=
  Matrix.of fun j i => let a := (edges i).val
    let p := U.air a.1
    let q := cfOriginalRawConfPoint31 U a.2
    let vp := (w j).1 a.1
    let vq := cfOriginalRawTangentAt31 (w j) a.2
    dArg (q-p) (vq-vp) - dArg (q-bar p) (vq-bar vp)

theorem cfOriginalRawCodimWedgeMatrix_read31 (G : Codim b m) (U : CFConfPlus31 K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (w : Fin G.arcs.card → CFOriginalRawTangent31 K b m) :
    cfOriginalRawCodimWedgeMatrix31 G U edges w =
      cfOriginalCodimWedgeMatrix31 G (cfNormalizeAffine31 U).val edges
        (fun j => cfOriginalAffineTangentBody31 (U.air 0).2 (cfNormalizeAffine31 U).val (w j)) := by
  apply Matrix.ext
  intro j i
  let x := (cfNormalizeAffine31 U).val
  let a := (edges i).val
  let s := (U.air 0).2
  let h := cfOriginalAffineTangentBody31 s x (w j)
  have hs : s ≠ 0 := ne_of_gt (U.positive 0)
  have hp : cfAffinePoint31 (U.air 0).1 s (aerial x a.1) = U.air a.1 :=
    cfOriginalRawConfPoint_restore31 U (.inl a.1)
  have hq := cfOriginalRawConfPoint_restore31 U a.2
  have hvp := cfOriginalAffineTangent_air31 s hs x (w j) a.1
  have hvq := cfOriginalAffineTangent_vertex31 s hs x (w j) a.2
  have he := cfGaugeAmbientEdge_restrict31 (U.air 0).1 s ((w j).1 0).1 ((w j).1 0).2 hs x h a.1 a.2
  rw [cfGaugeAmbientEdge31,hp,hq,hvp,hvq] at he
  exact he

theorem cfOriginalRawCodimWedgeDet_read31 (G : Codim b m) (U : CFConfPlus31 K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (w : Fin G.arcs.card → CFOriginalRawTangent31 K b m) :
    (cfOriginalRawCodimWedgeMatrix31 G U edges w).det =
      (cfOriginalCodimWedgeMatrix31 G (cfNormalizeAffine31 U).val edges
        (fun j => cfOriginalAffineTangentBody31 (U.air 0).2 (cfNormalizeAffine31 U).val (w j))).det := by
  rw [cfOriginalRawCodimWedgeMatrix_read31]

#print axioms cfOriginalRawConfPoint_restore31
#print axioms cfOriginalRawCodimWedgeMatrix_read31
#print axioms cfOriginalRawCodimWedgeDet_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
