import HigherReconstruction.DiagonalWalkNativeMuSelfThree31

/-! The same uncurved dg Table structural cochain has vanishing
self-brace on *every* original composable word, with no characteristic
restriction. Beyond three inputs both outer faces and the output vanish. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d s t m x₀ : S} {p q j i n : ℤ}
set_option maxHeartbeats 1510000
set_option synthInstance.maxHeartbeats 155000

theorem lastStep31_nativePrefixThree_zero (a : (L.hom d z).X p)
    (b : (L.hom t d).X q) (c : (L.hom m t).X j) (v : Walk L y m)
    (e : (L.hom s y).X i) (w : Walk L x s)
    (h : (cons a (.cons b (.cons c v))).deg+(i-1+w.deg)+2+1=n) :
    lastStep31 (nativeStructure31 L) (.cons a (.cons b (.cons c v))) e w h=0 := by
  cases w with
  | nil =>
      rw [lastStep31_nil,finalFace,nativeStructure31_higher a b c v,map_zero,LinearMap.zero_apply]
      simp only [twist,neg_zero,ite_self]
  | cons u w => rfl

theorem scanLast31_nativePrefixThree_zero (a : (L.hom d z).X p)
    (b : (L.hom t d).X q) (c : (L.hom m t).X j) (w : Walk L x y) :
    ∀ (v : Walk L y m) (h : (cons a (.cons b (.cons c v))).deg+w.deg+2+1=n),
      scanLast31 (nativeStructure31 L) (.cons a (.cons b (.cons c v))) w h=0 := by
  induction w with
  | nil =>
      intro v h
      exact scanLast31_nil (nativeStructure31 L) (.cons a (.cons b (.cons c v))) h
  | @cons u₀ y i e w ih =>
      intro v h
      let v' := v.append (.cons e (.nil u₀))
      have h' : (cons a (.cons b (.cons c v'))).deg+w.deg+2+1=n := by
        change p-1+(q-1+(j-1+(v.append (.cons e (.nil u₀))).deg))+w.deg+2+1=n
        rw [deg_append,deg_cons,deg_nil]
        simp only [deg_cons] at h
        omega
      rw [scanLast31_cons,lastStep31_nativePrefixThree_zero,zero_add]
      exact ih v' h'

theorem nativeStructure_selfBrace_higher31 (a : (L.hom d z).X p)
    (b : (L.hom t d).X q) (c : (L.hom m t).X j) (e : (L.hom x m).X i)
    (w : Walk L x₀ x) (h : (cons a (.cons b (.cons c (.cons e w)))).deg+(1+1+1)=n) :
    brace (nativeStructure31 L) (nativeStructure31 L) (.cons a (.cons b (.cons c (.cons e w)))) h=0 := by
  let f := nativeStructure31 L
  let W := cons (L:=L) a (.cons b (.cons c (.cons e w)))
  have hD : nativeOuterOutput31 f W h=0 := by
    unfold nativeOuterOutput31
    change rawDiffTransportLM31 (L.hom x₀ z) h ((L.hom x₀ z).d (W.deg+(1+1)) (nativeStructure31 L W rfl))=0
    rw [nativeStructure31_higher a b c (.cons e w),map_zero,map_zero]
  have hFront : front f W h=0 := by
    change front (nativeStructure31 L) (.cons a (.cons b (.cons c (.cons e w)))) h=0
    rw [front_cons,nativeStructure31_higher b c e w,map_zero]
    simp only [twist,neg_zero,ite_self]
  have hLast : scanLast31 f (.nil z) W (by rw [deg_nil,zero_add];exact h)=0 := by
    change scanLast31 (nativeStructure31 L) (.nil z) (.cons a (.cons b (.cons c (.cons e w)))) _=0
    rw [scanLast31_cons,lastStep31_cons,zero_add,
      scanLast31_cons,lastStep31_cons,zero_add,
      scanLast31_cons,lastStep31_cons,zero_add]
    exact scanLast31_nativePrefixThree_zero a b c (.cons e w) (.nil m) _
  rw [braceNativeOuter31,hD,hFront,hLast]
  simp

theorem nativeStructure_selfBrace_all31 (w : Walk L x z) (h : w.deg+(1+1+1)=n) :
    brace (nativeStructure31 L) (nativeStructure31 L) w h=0 := by
  cases w with
  | nil => exact nativeStructure_selfBrace_zero31 h
  | cons a u =>
    cases u with
    | nil => exact nativeStructure_selfBrace_one31 a h
    | cons b u =>
      cases u with
      | nil => exact nativeStructure_selfBrace_two31 a b h
      | cons c u =>
        cases u with
        | nil => exact nativeStructure_selfBrace_three31 a b c h
        | cons d u => exact nativeStructure_selfBrace_higher31 a b c d u h

theorem nativeStructure_selfComm_all31 (w : Walk L x z) (h : w.deg+(1+1+1)=n) :
    commutator (nativeStructure31 L) (nativeStructure31 L) w h=0 := by
  rw [commutator,nativeStructure_selfBrace_all31,nativeStructure_selfBrace_all31]
  simp only [twist,neg_zero,ite_self,sub_zero]

#print axioms lastStep31_nativePrefixThree_zero
#print axioms scanLast31_nativePrefixThree_zero
#print axioms nativeStructure_selfBrace_higher31
#print axioms nativeStructure_selfBrace_all31
#print axioms nativeStructure_selfComm_all31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
