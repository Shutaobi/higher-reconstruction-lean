import HigherReconstruction.DiagonalBRTVLiteralStandardTakahashiOrder21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerPrimeSplit21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftCokerPrimeFreeIff21
import HigherReconstruction.DiagonalBRTVLiteralCokerGrSplitPrimeFree21

/-! The internal forward nonfree-locus implication of the original
5719 order. At a fixed prime the predicate is freeness of the
actual original entry Coker, on the same two closure operations
and with the given generator as base. The converse classification
and geometric MCM thick comparison are not asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita SYStalk.OmegaCup31
open PointRecovery.Morita.Z2

universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private abbrev literalOriginalCokerFreeAtPrime21 (p : Ideal R) [p.IsPrime]
    (X : Z2.Label F) : Prop :=
  Module.Free (Localization p.primeCompl) (LocalizedModule p.primeCompl (s.entryCok X.down).M)

theorem literalStandardConeClosure_freeAtPrime21 (p : Ideal R) [p.IsPrime] (aAff : Affine F)
    {U V : Z2.Label F} (h : literalStandardConeClosure21 k U V)
    (hU : literalOriginalCokerFreeAtPrime21 s p U) : literalOriginalCokerFreeAtPrime21 s p V := by
  refine h (literalOriginalCokerFreeAtPrime21 s p) ?_ ?_ hU
  · intro Q T n e hT
    apply literalCokerGrSplit_freeAtPrime_fromParity21 (s:=s) (p:=p) aAff.nonzerodivisor e
    by_cases he : n%2=0
    · rw [if_pos he]
      exact hT
    · rw [if_neg he]
      exact (literalSignedShiftCoker_freeAtPrime_iff21 s p T.down aAff).mpr hT
  · intro Q T a hQ hT
    exact literalStandardClosedCoker_freeAtPrime_of_ends21 (s:=s) (p:=p) a aAff.nonzerodivisor hT
      ((literalSignedShiftCoker_freeAtPrime_iff21 s p Q.down aAff).mpr hQ)

theorem literalStandardConeClosure_nonfreeSubset21 (aAff : Affine F)
    {U V : Z2.Label F} (h : literalStandardConeClosure21 k U V) :
    (s.actualLiteralEntryCokerRep31).nf V ⊆ (s.actualLiteralEntryCokerRep31).nf U := by
  intro p hp
  obtain ⟨hPrime,hV⟩ := hp
  letI : p.IsPrime := hPrime
  exact ⟨hPrime,fun hU => hV (literalStandardConeClosure_freeAtPrime21 s p aAff h hU)⟩

#print axioms literalStandardConeClosure_freeAtPrime21
#print axioms literalStandardConeClosure_nonfreeSubset21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
