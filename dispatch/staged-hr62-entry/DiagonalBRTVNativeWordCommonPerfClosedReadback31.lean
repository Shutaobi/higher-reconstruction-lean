import HigherReconstruction.DiagonalBRTVNativeWordTableHZeroComparison31
import HigherReconstruction.DiagonalBRTVOriginalTableClosedHZeroReadback31
import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31
import HigherReconstruction.DiagonalBRTVSelectedCommonPerfMarkedNaturality31

/-! Given actual chain data into the hom lift of the chosen original
table, the ordinary common-source comparison reads from that same
map on literal native zero words. To identify the selected arrow it
suffices to preserve units, composition on closed H⁰ representatives,
and the ordinary marking square; no quasi-full faithfulness is used.
None of those mapping data is postulated to exist for the chosen S. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open CategoryTheory BoundedCoh BoundedQuotient SYStalk.StalkBounded
open PointRecovery PointRecovery.Morita TableHomLift31
open DiagonalClasses (cls onH)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "Kₚ" => nativePerfectK31 R
local notation "Orig" => Table.OriginalHZeroObj31 (S.model.dg)
variable (D : Table.ClosedHZeroReadback31 (nativeWordTable31 k Kₚ) (liftTable S.model.dg))

def nativeWordHZeroToOriginalClosed31 : WordHZeroObj31 k Kₚ ⥤ Orig :=
  (nativeWordStandardHZeroFunctor31 k Kₚ ⋙ Table.closedHZeroReadbackFunctor31 D) ⋙
    liftTableHZeroDown31 S.model.dg

def nativeWordCommonPerfClosed31 : SecondDerived31 R ⥤ Orig :=
  wordImageAfterPerf31 k ⋙ nativeWordHZeroToOriginalClosed31 k S D

def nativeWordCommonPerfClosedStalkValue31 {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    (S.model.dg).Hom (D.obj (object M)) (D.obj (object N)) 0 :=
  (liftHZeroEquiv31 S.model.dg (D.obj (object M)) (D.obj (object N))).symm
    (onH (D.chain (object M) (object N)) 0
      (cls (nativeWordCochain31 k Kₚ (object M) (object N)) 0
        (wordZeroCycle31 k Kₚ (ordinary (M:=M) (N:=N) f).val (ordinary (M:=M) (N:=N) f).property)))

theorem nativeWordCommonPerfClosed31_stalk_map {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    (nativeWordCommonPerfClosed31 k S D).map (commonPerfStalkMap31 (M:=M) (N:=N) f) =
      nativeWordCommonPerfClosedStalkValue31 k S D f := by
  change (nativeWordHZeroToOriginalClosed31 k S D).map
    ((wordImageAfterPerf31 k).map ((qPerf31 R).map ((qAc R).map
      (show object M ⟶ object N from SYStalk.StalkComplex.morphism f)))) = _
  rw [wordImageAfterPerf_map_native31 k]
  change (liftHZeroEquiv31 S.model.dg (D.obj (object M)) (D.obj (object N))).symm
    (onH (D.chain (object M) (object N)) 0
      (nativeWordStandardHZeroEquiv31 k Kₚ (object M) (object N)
        (wordHZeroClass31 k Kₚ (object M) (object N)
          (wordZeroCycle31 k Kₚ (ordinary (M:=M) (N:=N) f).val (ordinary (M:=M) (N:=N) f).property)))) = _
  rw [nativeWordStandardHZeroEquiv31_class]
  rfl

variable (a : ∀ M : Coh R, (S.model.dg).Match (D.obj (object M)) (S.coh.atModule M))

/-- The remaining input is precisely the original marking square on
actual classes from the supplied chain data. It is not inferred from
the mere ability to name the same endpoints. -/
def commonPerfOriginalReadback_of_nativeWordClosed31
    (read : ∀ {M N : Coh R} (f : M.M →ₗ[R] N.M),
      (S.model.dg).comp (zero_add (0:ℤ)) (Table.degreeZero (a N).f)
        (nativeWordCommonPerfClosedStalkValue31 k S D f) =
      (S.model.dg).comp (zero_add (0:ℤ)) (S.coh.fromMap (M:=M) (N:=N) f) (Table.degreeZero (a M).f)) :
    CommonPerfOriginalStalkReadback31 k S (nativeWordCommonPerfClosed31 k S D) where
  mark M := Table.originalHZeroMatchIso31 S.model.dg (a M)
  natural f := by
    rw [nativeWordCommonPerfClosed31_stalk_map]
    exact read f

#print axioms nativeWordHZeroToOriginalClosed31
#print axioms nativeWordCommonPerfClosed31
#print axioms nativeWordCommonPerfClosed31_stalk_map
#print axioms commonPerfOriginalReadback_of_nativeWordClosed31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
