import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalRightSuffixRead21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightInheritedPairSum21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightLastPairRoster21

/-! In the original nonempty B prefix, the one new last merger under
H_R opposes H_R after the old exterior-right product. This identifies
the literal nested last-pair reader at its actual external phase and
uses the exact target cast, with the original shorter index retained. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalRightNewPair_read_extra21 {b₁ : T} {a₁ : S}
    (n : ℤ) (I : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (j p r : ℤ)
    (x : NativeKellerMixedBarExteriorCell21 F a b (nativeKellerMixedAppendLastB21 I b₀ p) j r) :
    let J := nativeKellerMixedAppendLastB21 I b₀ p
    let J' := nativeKellerMixedAppendLastB21 J b r
    let K' := nativeKellerMixedAppendLastB21 I b (p+r)
    let d := j+(nativeHochDeg31 I.aPrefix+I.middleDegree)
    let s := nativeKellerMixedBarExteriorRightExtra21 F a b J j r
    let s' := nativeKellerMixedBarExteriorRightExtra21 F a b I j (p+r)
    let old := nativeKellerMixedBarExteriorRightSignedOuter21 F a b I b₀ j (rfl : p+r=p+r)
    let read := fun K : NativeGraphKellerIndex21 b a₁ => nativeKellerMixedBarExteriorTotalRead21 F a b n K j 0
    let P := nativeKellerSideNestedLastPairSite21 (x:=b) (b₀:=b₀) I.bSuffix p r
    nativeKellerMixedBarExteriorRightPairRead21 F a b J' j d read P (s x) =
      -(read K' (s' (old x))) := by
  intro J J' K' d s s' old read P
  let A := nativeKellerSidePairFace21 M P d
  let e := nativeKellerSideNestedLastPair_target21 M (x:=b) (b₀:=b₀) I.bSuffix p r d
  let δ := nativeKellerMixedBarExteriorRightRosterLastPair21 F a b I b₀ j p r
  have hRead : nativeKellerMixedBarExteriorRightPairRead21 F a b J' j d read P (s x) =
      read K' (δ (s x)) := by
    have h := LinearMap.congr_fun
      (nativeKellerMixedBarExteriorTotalRightSuffixRead_cast21 F a b J' n j 0 0 e A.linear) (s x)
    simpa only [LinearMap.comp_apply,twist,if_pos (show (0 : ℤ)%2=0 by decide)] using h
  have hPair : δ (s x)= -(s' (old x)) :=
    LinearMap.congr_fun (nativeKellerMixedBarExteriorRightRosterLastPair_extra21 F a b I b₀ j p r) x
  exact hRead.trans ((congrArg (read K') hPair).trans (map_neg (read K') _))

#print axioms nativeKellerMixedBarExteriorTotalRightNewPair_read_extra21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
