import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftAMergeCancel21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftExtraCancel21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftHeadComm21

/-! On the exact nonempty A prefix of the original mixed exterior
cell, the A-exterior and the pure A-pair sector contract. Its outer
map is the degree-one left extension, with phase twist j on an
exterior of degree j. There is no A/P_F seam or B term here; at an
empty old A prefix the seam instead supplies the left augmentation
defect and cannot be discarded by this statement. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorLeftSignedOuter21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) {j p n : ℤ} (r : ℤ) (e : j+p=n) :
    NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a₂ p I) j r →ₗ[k]
      NativeKellerMixedBarExteriorCell21 F a b I n r :=
  twist j (nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r e)

private theorem nativeKellerMixedBarExteriorTwist_apply21 {U V : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (d : ℤ) (g : U →ₗ[k] V) (x : U) : (twist d g) x = twist d (g x) := by
  by_cases e : d%2=0
  · simp only [twist,if_pos e]
  · simp only [twist,if_neg e,LinearMap.neg_apply]

private theorem nativeKellerMixedBarExteriorNewOuter_afterExtra21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (p r : ℤ)
    (x : NativeKellerMixedBarExteriorCell21 F a b I p r) :
    nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a) I r (zero_add p)
      (nativeKellerMixedBarExteriorLeftExtra21 F a b I p r x) = x := by
  change (twist 0 (nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a) I r (zero_add p)))
    (nativeKellerMixedBarExteriorLeftExtra21 F a b I p r x) = x
  simp only [twist,if_pos (show (0 : ℤ)%2=0 by decide)]
  exact LinearMap.congr_fun (nativeKellerMixedBarExteriorLeftOuter_extra21 F a b I p r) x

private theorem nativeKellerMixedBarExteriorHead_outerOpposite21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    (x : NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a₂ p I) j r) :
    nativeKellerMixedBarExteriorLeftHeadMerge21 F a b (a₂:=a₂) I j p r
        (nativeKellerMixedBarExteriorLeftExtra21 F a b (nativeGraphKellerIndexPrepend21 a₂ p I) j r x) =
      -(nativeKellerMixedBarExteriorLeftExtra21 F a b I (j+p) r
        (nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p) x)) := by
  let d := nativeKellerMixedBarExteriorLeftOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p)
  let s := nativeKellerMixedBarExteriorLeftExtra21 F a b I (j+p) r
  have h := LinearMap.congr_fun
    (nativeKellerMixedBarExteriorLeftHeadMerge_extra21 F a b (a₂:=a₂) I j p r) x
  calc
    _ = (twist (j-1) (s.comp d)) x := h
    _ = twist (j-1) (s (d x)) := nativeKellerMixedBarExteriorTwist_apply21 (j-1) (s.comp d) x
    _ = -twist j (s (d x)) := nativeKellerBarSideFace_twistPred21 j (s (d x))
    _ = -(s (twist j (d x))) := congrArg Neg.neg (twist_map s j (d x)).symm
    _ = _ := congrArg (fun z => -(s z)) (nativeKellerMixedBarExteriorTwist_apply21 j d x).symm

theorem nativeKellerMixedBarExteriorLeftNonemptyASector_cancel21 {b₀ : T} {a₁ a₂ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (j p r : ℤ)
    {V : Type h} [AddCommGroup V] [Module k V]
    (read : ∀ K : NativeGraphKellerIndex21 b₀ a,
      NativeKellerMixedBarExteriorCell21 F a b K 0 r →ₗ[k] V)
    (keep : NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a₂ p I) j r →ₗ[k] V)
    (x : NativeKellerMixedBarExteriorCell21 F a b (nativeGraphKellerIndexPrepend21 a₂ p I) j r) :
    let J := nativeGraphKellerIndexPrepend21 a₂ p I
    let J' := nativeGraphKellerIndexPrepend21 a j J
    let s := nativeKellerMixedBarExteriorLeftExtra21 F a b J j r
    let after := ((nativeKellerBarSideMergeFaces21 L J'.aPrefix 0).map (fun A =>
      read (nativeKellerMixedInternalFaceFromA21 F J' A).target
        (nativeKellerMixedBarExteriorAFace21 F a b J' 0 r A (s x)))).sum
    let before := ((nativeKellerBarSideMergeFaces21 L J.aPrefix j).map (fun A =>
      let K := (nativeKellerMixedInternalFaceFromA21 F J A).target
      read (nativeGraphKellerIndexPrepend21 a j K)
        (nativeKellerMixedBarExteriorLeftExtra21 F a b K j r
          (nativeKellerMixedBarExteriorAFace21 F a b J j r A x)))).sum
    let oldOut := read (nativeGraphKellerIndexPrepend21 a (j+p) I)
      (nativeKellerMixedBarExteriorLeftExtra21 F a b I (j+p) r
        (nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a₂) I r (rfl : j+p=j+p) x))
    let newOut := keep
      (nativeKellerMixedBarExteriorLeftSignedOuter21 F a b (a₂:=a) J r (zero_add j) (s x))
    (newOut + after) + (oldOut + before) = keep x := by
  intro J J' s after before oldOut newOut
  let K := nativeGraphKellerIndexPrepend21 a (j+p) I
  let head := nativeKellerMixedBarExteriorLeftHeadMerge21 F a b (a₂:=a₂) I j p r
  let lead := read K (head (s x))
  have hnew : newOut=keep x := congrArg keep
    (nativeKellerMixedBarExteriorNewOuter_afterExtra21 F a b J j r x)
  have hsum := nativeKellerMixedBarExteriorLeftInheritedAMerge_cancel21 F a b J j r read x
  change after+before=lead+0 at hsum
  have hlead : lead = -oldOut := by
    have e := nativeKellerMixedBarExteriorHead_outerOpposite21 F a b (a₂:=a₂) I j p r x
    exact (congrArg (read K) e).trans (map_neg (read K) _)
  calc
    _ = newOut + ((after+before)+oldOut) := by ac_rfl
    _ = keep x + ((lead+0)+oldOut) :=
      congrArg₂ (· + ·) hnew (congrArg (fun z => z+oldOut) hsum)
    _ = _ := by rw [add_zero,hlead,neg_add_cancel,add_zero]

#print axioms nativeKellerMixedBarExteriorLeftSignedOuter21
#print axioms nativeKellerMixedBarExteriorLeftNonemptyASector_cancel21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
