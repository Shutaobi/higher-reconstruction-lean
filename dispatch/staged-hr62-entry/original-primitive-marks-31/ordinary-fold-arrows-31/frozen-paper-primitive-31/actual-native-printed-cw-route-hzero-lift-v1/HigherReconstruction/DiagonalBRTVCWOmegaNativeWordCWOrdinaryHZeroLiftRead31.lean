import HigherReconstruction.DiagonalBRTVCWOmegaNativeWordCWRoute31
import HigherReconstruction.DiagonalBRTVCWOmegaActualWordNativeSame31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSingularity31
import HigherReconstruction.DiagonalBRTVTableHomLiftOriginalHZero31
import HigherReconstruction.DiagonalBRTVNativeWordTableHZeroComparison31

/-! The ordinary class map of the *actual* CW93 forward route on
native stalk words is the Hom lift of the same original Θ. The
proof reads the arrow's actual H⁰ map, not an object-carries witness
or a choice of a comparison with another Hochschild model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita BoundedCoh BoundedQuotient StalkBounded
open FormalDiagonalHessian
open DiagonalTower (Chain)
open DiagonalClasses (H onH)
open BoundedSingularHom (boundedThetaHZero31)
open CWArityRows31 (actualCW73FirstDerivedHomInvariant31)
open TableHomLift31 (liftTable liftOriginalHZeroFunctor31 liftHGradeEquiv31)
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "Kₚ" => nativePerfectK31 R
local notation "W" => nativeWordTable31 k (Kₚ)
local notation "SY" => actualSYTable31 k (R:=R)
local notation "CW₁" => actualCW73FirstDerivedHomInvariant31 (R:=R) k

abbrev nativeWordCWOriginalStalkLift31 : OriginalCohCat31 R ⥤
    Table.OriginalHZeroObj31 (liftTable (SY)) :=
  actualSYCoherentProjectionFunctor31 k (R:=R) ⋙ liftOriginalHZeroFunctor31 (SY)

variable {I : Type v} [Fintype I] [IsLocalRing R] {F : P k I}
variable (s : Fibre k R F) (hCW : CW93PublishedFiniteStatement31 k R)
local notation "Rρ" => (nativeWordCWRoute31 k s hCW).originalHZeroEquiv31.functor

abbrev nativeWordCWWordToLiftedHZero31 : WordHZeroObj31 k (Kₚ) ⥤
    Table.OriginalHZeroObj31 (liftTable (SY)) :=
  nativeWordStandardHZeroFunctor31 k (Kₚ) ⋙ (Rρ)

theorem nativeWordCWRouteHZero_liftAt31 (A B : BoundedCoh R) (z : H ((W).hom A B) 0) :
    ((Rρ).map (show (⟨A⟩ : Table.OriginalHZeroObj31 (W)) ⟶ ⟨B⟩ from z) :
      H ((liftTable (SY)).hom A B) 0) =
    liftHGradeEquiv31 ((SY).hom A B) 0 (actualSYWordOnH31 k (CW₁) A B 0 z) := by
  change (nativeWordCWQuasiEquiv31 k s hCW).originalHZeroEquiv31.functor.map
    (show (⟨A⟩ : Table.OriginalHZeroObj31 (W)) ⟶ ⟨B⟩ from z) = _
  rw [QuasiEquivalence.originalHZeroEquiv31_functor]
  change onH ((nativeWordCWQuasiEquiv31 k s hCW).toEmbedding.arrow.f A B) 0 z = _
  calc
    _ = onH ((actualSYWordLiftStrict31 k (CW₁)).map A B) 0 z := rfl
    _ = _ := actualSYWordLift_onH31 k (CW₁) A B 0 z

theorem nativeWordCWStalkLift_read31 {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    (nativeWordCWWordToLiftedHZero31 k s hCW).map
      ((wordHZeroChainFunctor31 k (Kₚ)).map
        (show object M ⟶ object N from StalkComplex.morphism (M:=M) (N:=N) f)) =
    (nativeWordCWOriginalStalkLift31 k (R:=R)).map
      (show (⟨M⟩ : OriginalCohCat31 R) ⟶ ⟨N⟩ from f) := by
  let f₀ : object M ⟶ object N := StalkComplex.morphism (M:=M) (N:=N) f
  let z : H ((W).hom (object M) (object N)) 0 :=
    nativeWordStandardHZeroEquiv31 k (Kₚ) (object M) (object N)
      ((wordHZeroChainFunctor31 k (Kₚ)).map f₀)
  let C₀ := ((SY).hom (object M) (object N))
  have hθ : actualSYWordOnH31 k (CW₁) (object M) (object N) 0 z =
      boundedThetaHZero31 k (show Chain (object M).cochain (object N).cochain from f₀) :=
    actualSYWordNative_map_same31 k (CW₁) f₀
  change ((Rρ).map
      (show (⟨object M⟩ : Table.OriginalHZeroObj31 (W)) ⟶ ⟨object N⟩ from z) :
        H ((liftTable (SY)).hom (object M) (object N)) 0) =
    liftHGradeEquiv31 C₀ 0
      (boundedThetaHZero31 k (show Chain (object M).cochain (object N).cochain from f₀))
  exact (nativeWordCWRouteHZero_liftAt31 k s hCW (object M) (object N) z).trans
    (congrArg (liftHGradeEquiv31 C₀ 0) hθ)

#print axioms nativeWordCWRouteHZero_liftAt31
#print axioms nativeWordCWStalkLift_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
