import HigherReconstruction.DiagonalBRTVOriginalCohSplitFunctor31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroPreadditive31
import HigherReconstruction.DiagonalBRTVActualGammaProjectionAdd31

/-! The actual Γ and S functors preserve this chosen ordinary splitting.
Given the two actual summand matches, the true middle match is the
explicit block comparison and it intertwines the same inclusion and
retraction. No arbitrary global naturality is inferred. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [Fintype I] [DecidableEq I] {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (J : ExactImage R Y.G Γ)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] originalCohPreadditive31 Table.originalHZeroPreadditive31
local notation "𝒢" => originalGammaInSing31 p J
local notation "𝒬" => originalSProjection31 p

private local instance : (𝒢).Additive where
  map_add {X Y} f g := by
    have h := map_add (p.originalGammaInSingAdd31 J X Y) f g
    simpa only [p.originalGammaInSingAdd31_read J] using h

private local instance : (𝒬).Additive where
  map_add {X Y} f g := map_add (p.singular.coh.fromMap (M:=X.coh) (N:=Y.coh)) f g

variable {A B : Coh R} (i : A.M →ₗ[R] B.M) (r : B.M →ₗ[R] A.M)
    (h : r.comp i = LinearMap.id)
local notation "A₀" => (⟨A⟩ : OriginalCohCat31 R)
local notation "B₀" => (⟨B⟩ : OriginalCohCat31 R)
local notation "Q₀" => (⟨originalCohSplitComplement31 i r h⟩ : OriginalCohCat31 R)

def actualGammaSplitMiddleEta31 (eA : (𝒢).obj A₀ ≅ (𝒬).obj A₀)
    (eQ : (𝒢).obj Q₀ ≅ (𝒬).obj Q₀) :
    (𝒢).obj B₀ ≅ (𝒬).obj B₀ :=
  ((originalCohActualSplitPair31 i r h).mapped31 (𝒢)).middleIso31
    ((originalCohActualSplitPair31 i r h).mapped31 (𝒬)) eA eQ

theorem actualGammaSplitMiddleEta31_inc (eA : (𝒢).obj A₀ ≅ (𝒬).obj A₀)
    (eQ : (𝒢).obj Q₀ ≅ (𝒬).obj Q₀) :
    (𝒢).map (X:=A₀) (Y:=B₀) i ≫ (p.actualGammaSplitMiddleEta31 J i r h eA eQ).hom =
      eA.hom ≫ (𝒬).map (X:=A₀) (Y:=B₀) i := by
  exact ((originalCohActualSplitPair31 i r h).mapped31 (𝒢)).middleHom31_i
    ((originalCohActualSplitPair31 i r h).mapped31 (𝒬)) eA.hom eQ.hom

theorem actualGammaSplitMiddleEta31_ret (eA : (𝒢).obj A₀ ≅ (𝒬).obj A₀)
    (eQ : (𝒢).obj Q₀ ≅ (𝒬).obj Q₀) :
    (𝒢).map (X:=B₀) (Y:=A₀) r ≫ eA.hom =
      (p.actualGammaSplitMiddleEta31 J i r h eA eQ).hom ≫ (𝒬).map (X:=B₀) (Y:=A₀) r := by
  exact (((originalCohActualSplitPair31 i r h).mapped31 (𝒢)).middleHom31_p
    ((originalCohActualSplitPair31 i r h).mapped31 (𝒬)) eA.hom eQ.hom).symm

#print axioms actualGammaSplitMiddleEta31
#print axioms actualGammaSplitMiddleEta31_inc
#print axioms actualGammaSplitMiddleEta31_ret
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
