import HigherReconstruction.DiagonalBRTVNativeWordRawChainCone31
import HigherReconstruction.DiagonalBRTVNativeWordHZeroDoubleLocalization31
import HigherReconstruction.DiagonalBRTVNativeWordTableHZeroComparison31
import HigherReconstruction.DiagonalBRTVNativeWordShifts31

/-! The actual word table reads a raw chain map strictly as its own
length-zero cycle, including composition. A genuine native quasi gets an
inverse in table H0 via the already verified ordinary localization, without
identifying this H0 with any separately selected target model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

theorem nativeWordChainCycle_comp31 (f : A ⟶ B) (g : B ⟶ C) :
    (nativeWordTable31 k K).zcomp (zero_add 0)
      (nativeWordChainCycle31 k K g) (nativeWordChainCycle31 k K f) =
        nativeWordChainCycle31 k K (f ≫ g) := by
  apply Subtype.ext
  change (nativeWordTable31 k K).m (zero_add 0) (nativeWordChainCycle31 k K g).val
    (nativeWordChainCycle31 k K f).val = (nativeWordChainCycle31 k K (f ≫ g)).val
  rw [nativeWordChainCycle_val31, nativeWordChainCycle_val31, nativeWordChainCycle_val31,
    nativeWord_m_zeroWords31, regrade_refl_word]
  exact congrArg (zeroWord k K) (ofChain_comp (A:=A) (B:=B) (C:=C) g f).symm

def nativeWordStandardChainFunctor31 :
    BoundedCoh R ⥤ Table.OriginalHZeroObj31 (nativeWordTable31 k K) :=
  wordHZeroChainFunctor31 k K ⋙ nativeWordStandardHZeroFunctor31 k K

theorem nativeWordStandardChain_read31 (f : A ⟶ B) :
    (nativeWordStandardChainFunctor31 k K).map f =
      Table.degreeZero (nativeWordChainCycle31 k K f) := by
  let x := ofChain (A:=A) (B:=B) f
  let c := wordZeroCycle31 k K x.val x.property
  change nativeWordStandardHZeroEquiv31 k K A B (wordHZeroClass31 k K A B c) =
    Table.degreeZero (nativeWordChainCycle31 k K f)
  rw [nativeWordStandardHZeroEquiv31_class]
  exact congrArg (fun z : (nativeWordTable31 k K).ZMap A B 0 => Table.degreeZero z)
    (Subtype.ext (nativeWordChainCycle_val31 k K f).symm)

theorem nativeWordChainCycle_invertible_of_quasi31 (f : A ⟶ B) (hf : (quasiIso R) f) :
    (nativeWordTable31 k (nativePerfectK31 R)).Invertible
      (Table.degreeZero (nativeWordChainCycle31 k (nativePerfectK31 R) f)) := by
  let Kₚ := nativePerfectK31 R
  let F := wordHZeroChainFunctor31 k Kₚ
  let G := nativeWordStandardHZeroFunctor31 k Kₚ
  letI : IsIso (F.map f) := wordHZeroChain_inverts_quasi31 k f hf
  have hinv : IsIso (G.map (F.map f)) := inferInstance
  have hread := nativeWordStandardChain_read31 k Kₚ f
  change G.map (F.map f) = Table.degreeZero (nativeWordChainCycle31 k Kₚ f) at hread
  exact (Table.originalHZero_isIso_iff31 (nativeWordTable31 k Kₚ)
    (Table.degreeZero (nativeWordChainCycle31 k Kₚ f))).mp (hread ▸ hinv)

#print axioms nativeWordChainCycle_comp31
#print axioms nativeWordStandardChainFunctor31
#print axioms nativeWordStandardChain_read31
#print axioms nativeWordChainCycle_invertible_of_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
