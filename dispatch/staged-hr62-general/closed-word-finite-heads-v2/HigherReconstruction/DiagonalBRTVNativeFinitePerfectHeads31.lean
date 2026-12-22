import HigherReconstruction.DiagonalBRTVNativeHomotopyIffDelta31
import HigherReconstruction.DiagonalBRTVNativePerfectHeadDenominator31

/-!
A finite family of closed native degree-zero heads with possibly distinct
perfect sources can be killed by one common composite of literal mapping
cone generators. No closure of the perfect class under direct sums is
needed. We only assert that the composite is inverted, not that its own
cone satisfies the generator property.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh

open CategoryTheory
open DiagonalTower (Chain)
open NativeHomotopy
universe u
variable {R : Type u} [CommRing R]

private def nativeHeadZeroChain31 (A B : BoundedCoh R) : Chain A.cochain B.cochain where
  app _ := 0
  comm _ _ := by simp only [LinearMap.zero_apply, map_zero]

/-- The same native homotopy relation against its zero chain map. -/
def NativeHeadNull31 {A B : BoundedCoh R} (f : A ⟶ B) : Prop :=
  NativeHomotopic (A:=A) (B:=B) f (nativeHeadZeroChain31 A B)

theorem nativeHeadNull_iff31 {A B : BoundedCoh R} (f : A ⟶ B) :
    NativeHeadNull31 f ↔ ∃ h : Homogeneous A B (-1),
      delta (-1) h = (ofChain (A:=A) (B:=B) f).val := by
  have h := NativeMinus.nativeHomotopy_iff_delta31 (A:=A) (B:=B)
    f (nativeHeadZeroChain31 A B)
  have h0 : (nativeHeadZeroChain31 A B).app = (0 : Homogeneous A B 0) := rfl
  rw [h0, sub_zero] at h
  exact h

theorem nativeHeadNull_post31 {A B C : BoundedCoh R} {f : A ⟶ B}
    (v : B ⟶ C) (hf : NativeHeadNull31 f) :
    NativeHeadNull31 (f ≫ v) := by
  obtain ⟨H,hH⟩ := native_comp_right (A:=A) (B:=B) (C:=C) v hf
  refine ⟨H, ?_⟩
  intro i x
  simpa only [Chain.comp, nativeHeadZeroChain31, LinearMap.comp_apply,
    LinearMap.zero_apply, map_zero] using hH i x

/-- Closed head arrow ending in the fixed object, with its actual perfect
source (not a replacement chosen after localization). -/
structure NativePerfectHead31 (Y : BoundedCoh R) where
  source : BoundedCoh R
  arrow : source ⟶ Y
  perfect : nativePerfectK31 R source

def nativePerfectHeadPost31 {Y Z : BoundedCoh R} (s : Y ⟶ Z)
    (a : NativePerfectHead31 Y) : NativePerfectHead31 Z :=
  ⟨a.source, a.arrow ≫ s, a.perfect⟩

theorem nativePerfectHead_clear31 {Y : BoundedCoh R} (a : NativePerfectHead31 Y) :
    ∃ (Z : BoundedCoh R) (s : Y ⟶ Z),
      IsIso ((qAc R ⋙ qPerf31 R).map s) ∧ NativeHeadNull31 (a.arrow ≫ s) := by
  let f := ofChain (A:=a.source) (B:=Y) a.arrow
  let Z := NativeCone31.cone f.val f.property
  let s : Y ⟶ Z := NativeCone31.perfectHeadDenominator31 f.val f.property
  obtain ⟨hs, b, hb⟩ := NativeCone31.perfectHeadDenominator_kills31 f.val f.property a.perfect
  refine ⟨Z, s, qPerf31_inverts_native s hs, (nativeHeadNull_iff31 (a.arrow ≫ s)).2 ?_⟩
  refine ⟨b, hb.trans ?_⟩
  exact (ofChain_comp (A:=a.source) (B:=Y) (C:=Z) s a.arrow).symm

theorem nativeFinitePerfectHeads_clear31 (n : ℕ) :
    ∀ (Y : BoundedCoh R) (heads : Fin n → NativePerfectHead31 Y),
      ∃ (Z : BoundedCoh R) (s : Y ⟶ Z),
        IsIso ((qAc R ⋙ qPerf31 R).map s) ∧
          ∀ i : Fin n, NativeHeadNull31 ((heads i).arrow ≫ s) := by
  induction n with
  | zero =>
      intro Y heads
      refine ⟨Y, 𝟙 Y, ?_, ?_⟩
      · rw [CategoryTheory.Functor.map_id (qAc R ⋙ qPerf31 R)]
        infer_instance
      · intro i
        exact Fin.elim0 i
  | succ n ih =>
      intro Y heads
      obtain ⟨Z,s,hs,ha⟩ := nativePerfectHead_clear31 (heads 0)
      let tail : Fin n → NativePerfectHead31 Z :=
        fun i => nativePerfectHeadPost31 s (heads i.succ)
      obtain ⟨W,t,ht,hTail⟩ := ih Z tail
      letI : IsIso ((qAc R ⋙ qPerf31 R).map s) := hs
      letI : IsIso ((qAc R ⋙ qPerf31 R).map t) := ht
      refine ⟨W, s ≫ t, ?_, ?_⟩
      · rw [Functor.map_comp]
        infer_instance
      · intro i
        refine Fin.cases (motive := fun j => NativeHeadNull31 ((heads j).arrow ≫ (s ≫ t)))
          ?_ (fun j => ?_) i
        · simpa only [Category.assoc] using nativeHeadNull_post31 t ha
        · have hj : NativeHeadNull31 (((heads j.succ).arrow ≫ s) ≫ t) := hTail j
          simpa only [Category.assoc] using hj

#print axioms nativeHeadNull_iff31
#print axioms nativeHeadNull_post31
#print axioms nativePerfectHead_clear31
#print axioms nativeFinitePerfectHeads_clear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
