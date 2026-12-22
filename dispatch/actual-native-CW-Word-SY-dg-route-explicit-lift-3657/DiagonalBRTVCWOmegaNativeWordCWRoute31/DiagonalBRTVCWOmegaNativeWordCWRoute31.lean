import HigherReconstruction.DiagonalBRTVCWOmegaCor93PublishedFibreApplication31
import HigherReconstruction.DiagonalEnhancementRoute

/-! A dg route from the *actual* finite-support native quotient to the
*actual* SY table. Its map is the already verified all-degree word
evaluation, and its object map is literally the identity. The
target Hom is universe-lifted to match the source words. This is
the CW comparison under the exact named finite CW input, not the
BRTV route from the original literal MF, nor an unlifted route that
can be substituted into the original Raw interface. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open PointRecovery.Morita BoundedCoh BoundedQuotient FormalDiagonalHessian
open TableHomLift31 (liftTable)
universe u v
variable (k R : Type u) [Field k] [CommRing R] [Algebra k R]
set_option maxRecDepth 4300

abbrev nativeWordCWSourceModel31 : PointRecovery.Morita.Category.{u,u+1,u+1} k :=
  ⟨BoundedCoh R,nativeWordTable31 k (nativePerfectK31 R)⟩

abbrev nativeWordCWTargetModel31 : PointRecovery.Morita.Category.{u,u+1,u+1} k :=
  ⟨BoundedCoh R,liftTable (actualSYTable31 k (R:=R))⟩

variable {R} {I : Type v} [Fintype I] [IsLocalRing R] {F : P k I} (s : Fibre k R F)
variable (hCW : CW93PublishedFiniteStatement31 k R)

def nativeWordCWQuasiEquiv31 :
    QuasiEquivalence (nativeWordCWSourceModel31 k R) (nativeWordCWTargetModel31 k R) where
  toEmbedding := ⟨id,nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW⟩
  dense A := ⟨A,⟨Table.Match.refl _ A⟩⟩

def nativeWordCWRoute31 : Route (nativeWordCWSourceModel31 k R) (nativeWordCWTargetModel31 k R) :=
  .forward (nativeWordCWQuasiEquiv31 k s hCW)

theorem nativeWordCWRoute_carriesSame31 (A : BoundedCoh R) :
    (nativeWordCWRoute31 k s hCW).carries A A :=
  ⟨Table.Match.refl _ A⟩

theorem nativeWordCWQuasiEquiv_arrow31 :
    (nativeWordCWQuasiEquiv31 k s hCW).toEmbedding.arrow =
      nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (k:=k) s hCW := rfl

def nativeWordCWEndPath31 (A : BoundedCoh R) :
    Table.Path ((nativeWordCWSourceModel31 k R).dg.full (fun _ : Unit => A))
      ((nativeWordCWTargetModel31 k R).dg.full (fun _ : Unit => A)) :=
  (nativeWordCWRoute31 k s hCW).restrict (fun _ : Unit => A) (fun _ : Unit => A)
    (fun _ => nativeWordCWRoute_carriesSame31 k s hCW A)

#print axioms nativeWordCWQuasiEquiv31
#print axioms nativeWordCWRoute31
#print axioms nativeWordCWRoute_carriesSame31
#print axioms nativeWordCWQuasiEquiv_arrow31
#print axioms nativeWordCWEndPath31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
