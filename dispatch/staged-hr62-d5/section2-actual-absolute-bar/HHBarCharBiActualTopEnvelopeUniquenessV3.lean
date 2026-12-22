import HigherReconstruction.HHBarCharBiActualTopEnvelopeRestriction
import HigherReconstruction.HHBarCharBiActualNormalizedWordEnvelope

/-! Uniqueness on the original unit generators. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalRight DiagonalTensor DiagonalOrdinary
  DiagonalWeights DiagonalEnriched FormalDiagonalHessian

universe u v
variable {k : Type u} {A I : Type v} [Field k] [Fintype I] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)
variable {b : I → P k I} (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ q, Function.Injective (α.f.app q))

private abbrev atomEnvelopeTensor (a c : A) :
    (total B.c B.c).X ((g c+1)+(g a+1)) :=
  DiagonalTensor.pure B.c B.c ⟨g c+1,g a+1,rfl⟩ (actualFrameAtom F c) (actualFrameAtom F a)

theorem actualNormalizedAtomTopCell_action (n : ℕ) (a c : A) (w : List A) (hw : w.length=n) :
    actualTopEnvelopeAct F α hi n
        (show degree g w+((g c+1)+(g a+1))=(g a+1)+degree g w+(g c+1) by omega)
        (atomEnvelopeTensor F a c)
        (frameActualMiddleAt D F.unit n (degree g w) (actualMiddleWord D n w hw)) =
      twist ((g a+1)*(degree g w+(g c+1))) (actualNormalizedAtomTopCell D n a c w hw) := by
  have hI : Function.LeftInverse (actualTopLengthRead D n ((g a+1)+degree g w+(g c+1)))
      (actualTopLengthIncl D n ((g a+1)+degree g w+(g c+1))) :=
    actualTopLengthRead_incl D n _
  apply hI.injective
  rw [actualTopEnvelopeAct_incl,Biaction.pure_action,twist_map]
  refine congrArg (fun z : (bar D).X ((g a+1)+degree g w+(g c+1)) =>
    twist ((g a+1)*(degree g w+(g c+1))) z) ?_
  apply Subtype.ext
  change left D (F.encode _ (actualFrameAtom F a))
      (right D (θ g 1 (F.encode _ (actualFrameAtom F c)))
        (frameActualMiddleAt D F.unit n (degree g w) (actualMiddleWord D n w hw)).val) =
    (actualNormalizedAtomTopCell D n a c w hw).val
  rw [actualEnvelopeUnitGenerator_val,actualNormalizedAtomTopCell_val F,actualMiddleWord_val]
  change left D (F.encode _ (actualFrameAtom F a))
      (right D (θ g 1 (F.encode _ (actualFrameAtom F c)))
        (letter F.unit.e * word w * letter (θ g 1 F.unit.e))) = _
  rw [F.unit.theta,right_apply,F.unit.leftUnit,
    mul_assoc (letter F.unit.e) (word w) (letter (θ g 1 (F.encode _ (actualFrameAtom F c)))),
    left_apply,F.unit.rightUnit,← mul_assoc]

private theorem envelopeSign_cancel {T : Type*} [AddCommGroup T] [Module k T]
    (j : ℤ) {x y : T} (h : koszulSign k j • x = koszulSign k j • y) : x=y := by
  have hs : koszulSign k j * koszulSign k j = 1 := by unfold koszulSign; split <;> simp
  have hh := congrArg (fun z : T => koszulSign k j • z) h
  simpa only [smul_smul,hs,one_smul] using hh

variable (N : ModuleR (enveloped α hi).source)

private theorem actualTopEnvelopeCochain_eq_normalizedAtoms (n : ℕ) {p : ℤ}
    {f h : (maps (actualTopEnvelopeModule F α hi n) N).X p}
    (agree : ∀ (q t : ℤ) (e : p+q=t) (w : (actualMiddleComplex D n).X q),
      restrictActualTopEnvelopeCochain F α hi N n e f w =
        restrictActualTopEnvelopeCochain F α hi N n e h w)
    (a c : A) (w : List A) (hw : w.length=n) {t : ℤ}
    (e : p+((g a+1)+degree g w+(g c+1))=t) :
    f.val () _ t ⟨e⟩ (actualNormalizedAtomTopCell D n a c w hw) =
      h.val () _ t ⟨e⟩ (actualNormalizedAtomTopCell D n a c w hw) := by
  let s := degree g w
  let r := (g c+1)+(g a+1)
  let q := (g a+1)+degree g w+(g c+1)
  let m := actualMiddleWord D n w hw
  let z := frameActualMiddleAt D F.unit n s m
  let v := atomEnvelopeTensor F a c
  have ea : s+r=q := by dsimp only [s,r,q]; omega
  have eq : p+q=t := e
  have ec : (p+s)+r=t := by omega
  have hfR : Respects f.val := f.property
  have hhR : Respects h.val := h.property
  have hf := @hfR () () s r q (p+s) t ea rfl eq ec v z
  have hh := @hhR () () s r q (p+s) t ea rfl eq ec v z
  have hz : f.val () s (p+s) ⟨rfl⟩ z = h.val () s (p+s) ⟨rfl⟩ z :=
    agree s (p+s) rfl m
  have hact : f.val () q t ⟨e⟩ (actualTopEnvelopeAct F α hi n ea v z) =
      h.val () q t ⟨e⟩ (actualTopEnvelopeAct F α hi n ea v z) :=
    hf.trans ((congrArg (N.act (X:=()) (Y:=()) (p+s) r t ec v) hz).trans hh.symm)
  have ha : actualTopEnvelopeAct F α hi n ea v z =
      twist ((g a+1)*(degree g w+(g c+1))) (actualNormalizedAtomTopCell D n a c w hw) :=
    actualNormalizedAtomTopCell_action F α hi n a c w hw
  rw [ha] at hact
  let j := (g a+1)*(degree g w+(g c+1))
  let cell : (actualTopLengthComplex D n).X q := actualNormalizedAtomTopCell D n a c w hw
  let ef : (actualTopLengthComplex D n).X q →ₗ[k] (N.c ()).X t := f.val () q t ⟨e⟩
  let eh : (actualTopLengthComplex D n).X q →ₗ[k] (N.c ()).X t := h.val () q t ⟨e⟩
  have ht : twist j cell = koszulSign k j • cell := twist_as_sign (k:=k) j cell
  have ht' : ef (twist j cell) = eh (twist j cell) := hact
  have hr : ef (koszulSign k j • cell) = eh (koszulSign k j • cell) :=
    (congrArg ef ht).symm.trans (ht'.trans (congrArg eh ht))
  have hs : koszulSign k j • ef cell = koszulSign k j • eh cell :=
    (map_smul ef (koszulSign k j) cell).symm.trans (hr.trans (map_smul eh (koszulSign k j) cell))
  exact envelopeSign_cancel (k:=k) j hs

theorem actualTopEnvelopeCochain_ext_unit (n : ℕ) {p : ℤ}
    {f h : (maps (actualTopEnvelopeModule F α hi n) N).X p}
    (agree : ∀ (q t : ℤ) (e : p+q=t) (w : (actualMiddleComplex D n).X q),
      restrictActualTopEnvelopeCochain F α hi N n e f w =
        restrictActualTopEnvelopeCochain F α hi N n e h w) : f=h := by
  apply graded_ext
  intro X q t e z
  cases X
  have hq : f.val () q t ⟨e⟩ = h.val () q t ⟨e⟩ := by
    apply actualTopWordValues_ext
    intro i
    obtain ⟨a,w,c,hw,hn,hd⟩ := actualTopWordPieces i
    subst q
    let j := actualNormalizedAtomIndex g n a c w hn
    have hij : i=j := Subtype.ext (congrArg FreeMonoid.ofList hw.symm)
    have hh : f.val () _ t ⟨e⟩ (koszulSign k (g c+1) • actualTopBasisWord j) =
        h.val () _ t ⟨e⟩ (koszulSign k (g c+1) • actualTopBasisWord j) :=
      actualTopEnvelopeCochain_eq_normalizedAtoms F α hi N n agree a c w hn e
    rw [map_smul,map_smul] at hh
    rw [hij]
    exact envelopeSign_cancel _ hh
  exact LinearMap.congr_fun hq z

#print axioms actualNormalizedAtomTopCell_action
#print axioms actualTopEnvelopeCochain_ext_unit
end HigherReconstruction.Characteristic.DiagonalBar
