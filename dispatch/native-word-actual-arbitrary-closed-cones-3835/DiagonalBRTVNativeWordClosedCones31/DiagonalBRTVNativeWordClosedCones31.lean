import HigherReconstruction.DiagonalBRTVTableTestPullMiddle31
import HigherReconstruction.DiagonalBRTVNativeWordDoubleDenominator31
import HigherReconstruction.DiagonalBRTVNativeWordRoofLeaves31
import HigherReconstruction.DiagonalBRTVSliding

/-! Cones in the actual native Word dg table, for every closed word,
not just ordinary raw zero words. The actual finite-length reduction
clears a word after a genuine denominator and a literal degree −1
boundary. We move the raw cone by this boundary and pull the same
test back across that denominator. No substitute Hom model is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "K" => nativePerfectK31 R
local notation "T" => nativeWordTable31 k K

theorem nativeWord_post_agrees_table31 {A B C : BoundedCoh R}
    (s : B ⟶ C) (w : (T).ZMap A B 0) :
    ((T).zcomp (zero_add 0) (nativeWordChainCycle31 k K s) w).val =
      nativeZeroPostWord31 k K (ofChain (A:=B) (B:=C) s).val 0 w.val := by
  change nativeWordTableM31 k K (zero_add 0) (nativeWordChainCycle31 k K s).val w.val = _
  rw [nativeWordChainCycle_val31,nativeWordTableM31_apply]
  rfl

theorem nativeWord_boundary_agrees_table31 (A B : BoundedCoh R) (u : Word k K A B (-1)) :
    (show ((T).hom A B).X 0 from ((T).hom A B).d (-1) u) =
      wordBoundaryRaw0_31 k K A B u := by
  change wordD31 k K (-1) u =
    concatWordTransport31 k K (show (-1:ℤ)+1=0 from rfl) (wordD31 k K (-1) u)
  rfl

theorem nativeWord_closedHasCone31 (A B : BoundedCoh R) (w : (T).ZMap A B 0) :
    ∃ C : BoundedCoh R, Table.HasCone w C := by
  have hw : wordD31 k K 0 w.val = 0 := w.property
  obtain ⟨C,s,hs,f,u,he⟩ := nativeClosedWord_has_zero_repr31 k A B w.val hw
  let ss := nativeWordChainCycle31 k K s
  let w' := (T).zcomp (zero_add 0) ss w
  let c := nativeWordRawChainConeTest31 k K f
  have hcf : c.f = nativeWordChainCycle31 k K f := nativeWordRawChainConeTest_f31 k K f
  have hcfv : c.f.val = zeroWord k K (ofChain (A:=A) (B:=C) f).val :=
    (congrArg Subtype.val hcf).trans (nativeWordChainCycle_val31 k K f)
  have hu : c.f.val + (show ((T).hom A C).X 0 from ((T).hom A C).d (-1) u) = w'.val :=
    (congrArg₂ (fun x y : Word k K A C 0 => x+y) hcfv
      (nativeWord_boundary_agrees_table31 k A C u)).trans
        (he.symm.trans (nativeWord_post_agrees_table31 k s w).symm)
  let c' := c.move w' u hu
  have hc' : c'.represents := (c.move_iff w' u hu).mpr
    (nativeWordRawChainConeTest_represents31 k K f)
  have hss : (T).Invertible (Table.degreeZero ss) :=
    nativeWordChainCycle_invertible_of_doubleDenominator31 k s hs
  have ec' : c'.f = (T).zcomp (zero_add 0) ss w := rfl
  exact ⟨chainCone31 f,c'.pullMiddle31 w ss ec',rfl,
    c'.pullMiddle_represents31 w ss ec' hc' hss⟩

theorem nativeWord_cones_actual31 : (T).Cones := nativeWord_closedHasCone31 k

theorem nativeWord_pretriangulated_actual31 : (T).Pretriangulated :=
  ⟨nativeWordShifts_actual31 k K,nativeWord_cones_actual31 k⟩

#print axioms nativeWord_post_agrees_table31
#print axioms nativeWord_boundary_agrees_table31
#print axioms nativeWord_closedHasCone31
#print axioms nativeWord_cones_actual31
#print axioms nativeWord_pretriangulated_actual31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
