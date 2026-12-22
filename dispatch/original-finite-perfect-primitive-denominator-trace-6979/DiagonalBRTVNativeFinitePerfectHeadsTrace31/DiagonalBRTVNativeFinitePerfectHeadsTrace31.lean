import HigherReconstruction.DiagonalBRTVNativePerfectHeadSelectedDenominator31
import HigherReconstruction.DiagonalBRTVNativePerfectConeTrace31

/-! Refine the actual finite native head clearing with the elementary
perfect witnesses retained, in the same head order and on the same raw
target inclusions and composite as its original construction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh

open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

theorem nativeFinitePerfectHeads_clearTrace31 (n : ℕ) :
    ∀ (Y : BoundedCoh R) (heads : Fin n → NativePerfectHead31 Y),
      ∃ (Z : BoundedCoh R) (s : Y ⟶ Z), NativePerfectConeTrace31 R s ∧
        ∀ i : Fin n, NativeHeadNull31 ((heads i).arrow ≫ s) := by
  induction n with
  | zero =>
      intro Y heads
      refine ⟨Y, 𝟙 Y, NativePerfectConeTrace31.nil (R:=R) Y, ?_⟩
      intro i
      exact Fin.elim0 i
  | succ n ih =>
      intro Y heads
      let a := heads 0
      let Z := nativePerfectHeadSelectedTarget31 a
      let s : Y ⟶ Z := nativePerfectHeadSelectedDenominator31 a
      obtain ⟨hs,ha⟩ := nativePerfectHeadSelectedDenominator_kills31 a
      let tail : Fin n → NativePerfectHead31 Z :=
        fun i => nativePerfectHeadPost31 s (heads i.succ)
      obtain ⟨W,t,ht,hTail⟩ := ih Z tail
      refine ⟨W, s ≫ t, NativePerfectConeTrace31.cons (R:=R) s t hs ht, ?_⟩
      intro i
      refine Fin.cases (motive := fun j => NativeHeadNull31 ((heads j).arrow ≫ (s ≫ t)))
        ?_ (fun j => ?_) i
      · simpa only [Category.assoc] using nativeHeadNull_post31 t ha
      · have hj : NativeHeadNull31 (((heads j.succ).arrow ≫ s) ≫ t) := hTail j
        simpa only [Category.assoc] using hj

#print axioms nativeFinitePerfectHeads_clearTrace31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
