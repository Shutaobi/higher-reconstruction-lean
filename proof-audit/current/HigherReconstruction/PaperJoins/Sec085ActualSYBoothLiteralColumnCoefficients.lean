import HigherReconstruction.PaperJoins.Sec085StrictDerivedQuotientEvalFromIdempotentBoundary
import HigherReconstruction.PaperJoins.Sec085ActualSYNativeBoundedConeSplit
import HigherReconstruction.PaperJoins.Sec085OriginalSYQuotientStalkWorldFromTwoTriangulatedProperties
import HigherReconstruction.DiagonalBRTVActualSYReferenceProjectiveStalk31
import HigherReconstruction.DiagonalBRTVCWActualCW73FirstDerived31
import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareSigns
import HigherReconstruction.KEColumn

/- The degree-zero ordinary action is the actual left regular action on
the original free column Λe. Its image of e factors through the single
literal projective R-stalk. Use the already constructed actual CW
epsilon for that projective to get a degree −1 boundary of this exact e.
The strict h-adjoined Q map then follows from all-word evaluation.
Nothing is assumed about the induced orbit or nonpositive bijectivity. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open CategoryTheory HigherReconstruction.Periodic
open HigherReconstruction.FiniteQuotient HigherReconstruction.FiniteQuotient.Standard
open Characteristic.K.HExt.Polar BRTV PointRecovery.Morita
open BRTV.SYStalk.OmegaCup31 BRTV.SYStalk.StalkBounded BRTV.BoundedCoh BRTV.BoundedQuotient
open BRTV.SYStalk.CWArityRows31
open HHPrimitive.COS HHBarMap.DGSide DiagonalWeights
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
variable (k R M : Type) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M]
local notation "Col" => FreeComponent.Column R M
local instance : Module.Finite R Col := ExactImage.finiteColumn R M
local notation "Λ" => Module.End R (R × M)
abbrev actualSYBoothSourceData85 : HAdjoin.Data k Λ := (C R M).data k
abbrev actualSYBoothColumnEval85 : Col ≃ₗ[R] (R × M) := (C R M).evalRegular
local notation "SrcQ" => (actualSYBoothSourceData85 k R M)
local notation "ecol" => (actualSYBoothColumnEval85 R M)

def actualSYBoothColumnCoh85 : BRTV.Coh R := { M := Col }

abbrev actualSYBoothColumnLabel85 : (actualOriginalSYChosenWorld85 k R).O :=
  actualOriginalSYStalkGamma85 k R Col

abbrev actualSYBoothColumnEnd85 : AlgebraDG k :=
  (actualOriginalSYChosenWorld85 k R).B.endDG (actualSYBoothColumnLabel85 k R M)

local notation "SYtbl" => actualSYTable31 k (R:=R)
local notation "ColObj" => object (actualSYBoothColumnCoh85 R M)
local notation "Y" => actualSYBoothColumnEnd85 k R M

omit [Module.Finite R M] in
private theorem actualRegularAction_one85 :
    ExactImage.regularAction (T:=R) (M:=M) (1:Λ) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  change (ecol).symm ((ecol) z) = z
  exact (ecol).symm_apply_apply z

omit [Module.Finite R M] in
private theorem actualRegularAction_zero85 :
    ExactImage.regularAction (T:=R) (M:=M) (0:Λ) = 0 := by
  apply LinearMap.ext
  intro z
  change (ecol).symm 0 = 0
  exact map_zero _

omit [Module.Finite R M] in
private theorem actualRegularAction_add85 (a b : Λ) :
    ExactImage.regularAction (a+b) = ExactImage.regularAction a + ExactImage.regularAction b := by
  apply LinearMap.ext
  intro z
  change (ecol).symm (a ((ecol) z) + b ((ecol) z)) =
    (ecol).symm (a ((ecol) z)) + (ecol).symm (b ((ecol) z))
  exact map_add _ _ _

omit [Module.Finite R M] in
private theorem actualRegularAction_mul85 (a b : Λ) :
    ExactImage.regularAction (a*b) =
      (ExactImage.regularAction a).comp (ExactImage.regularAction b) := by
  apply LinearMap.ext
  intro z
  change (ecol).symm (a (b ((ecol) z))) =
    (ecol).symm (a ((ecol) ((ecol).symm (b ((ecol) z)))))
  rw [LinearEquiv.apply_symm_apply]

omit [Module.Finite R M] in
private theorem actualRegularAction_algMap85 (r : k) :
    ExactImage.regularAction (T:=R) (M:=M) (algebraMap k Λ r) =
      (algebraMap k R r) • (LinearMap.id : Col →ₗ[R] Col) := by
  rw [IsScalarTower.algebraMap_eq k R Λ]
  apply LinearMap.ext
  intro z
  change (ecol).symm ((algebraMap R Λ (algebraMap k R r)) ((ecol) z)) =
    (algebraMap k R r) • z
  rw [Algebra.algebraMap_eq_smul_one]
  change (ecol).symm ((algebraMap k R r) • ((ecol) z)) = (algebraMap k R r) • z
  rw [map_smul, LinearEquiv.symm_apply_apply]

theorem actualSYCoherentCycle_compRaw85 {N P Q : BRTV.Coh R}
    (f : N.M →ₗ[R] P.M) (g : P.M →ₗ[R] Q.M) :
    (SYtbl).m (zero_add (0:ℤ)) (actualSYCoherentCycle31 k g).val (actualSYCoherentCycle31 k f).val =
      (actualSYCoherentCycle31 k (g.comp f)).val := by
  change (SYtbl).m (zero_add (0:ℤ)) (nativeSYBoundedHomogeneous85 k 0 (ordinary g).val)
      (nativeSYBoundedHomogeneous85 k 0 (ordinary f).val) =
    nativeSYBoundedHomogeneous85 k 0 (ordinary (g.comp f)).val
  rw [nativeSYBoundedHomogeneous_comp85]
  change nativeSYBoundedHomogeneous85 k 0 (regrade rfl (compose (ordinary g).val (ordinary f).val)) =
    nativeSYBoundedHomogeneous85 k 0 (ordinary (g.comp f)).val
  rw [regrade_refl_word, ordinary_comp]

private theorem actualSYCoherentCycle_rawId85 (N : BRTV.Coh R) :
    (actualSYCoherentCycle31 k (A:=N) (B:=N) (LinearMap.id : N.M →ₗ[R] N.M)).val =
      (SYtbl).id (object N) := by
  change (SYStalk.BoundedSingularHom.thetaCycle k
    (SYStalk.StalkComplex.morphism (M:=N) (N:=N) LinearMap.id)).val =
      (SYStalk.BoundedSingularHom.thetaCycle k (DiagonalTower.Chain.id (object N).cochain)).val
  have h : (SYStalk.StalkComplex.morphism (M:=N) (N:=N) LinearMap.id) =
      DiagonalTower.Chain.id (object N).cochain :=
    (OriginalCohCat31.stalkFunctor31 R).map_id ⟨N⟩
  rw [h]

def actualSYRegularRaw85 (a : Λ) : (Y).T :=
  actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) 0
    (actualSYCoherentCycle31 k (A:=actualSYBoothColumnCoh85 R M)
      (B:=actualSYBoothColumnCoh85 R M) (ExactImage.regularAction a)).val

/-- Actual strict representation of all ordinary coefficients, not an
independently chosen H-zero representation. -/
def nativeBoothActualRegularCoeff85 : Λ →ₐ[k] (Y).T where
  toFun := actualSYRegularRaw85 k R M
  map_one' := by
    change actualSYRegularRaw85 k R M 1 = actualTableRawSumId31 (SYtbl) (ColObj)
    unfold actualSYRegularRaw85 actualTableRawSumId31
    rw [actualRegularAction_one85 R M, actualSYCoherentCycle_rawId85]
  map_zero' := by
    unfold actualSYRegularRaw85
    rw [actualRegularAction_zero85 R M, actualSYCoherentCycle_zero31]
    exact map_zero _
  map_add' a b := by
    unfold actualSYRegularRaw85
    rw [actualRegularAction_add85 R M a b, actualSYCoherentCycle_add31]
    exact map_add _ _ _
  map_mul' a b := by
    change actualSYRegularRaw85 k R M (a*b) =
      actualTableRawSumMul31 (SYtbl) (actualSYRegularRaw85 k R M a) (actualSYRegularRaw85 k R M b)
    unfold actualSYRegularRaw85
    rw [actualRegularAction_mul85 R M a b]
    let c := (actualSYCoherentCycle31 k
      (A:=actualSYBoothColumnCoh85 R M) (B:=actualSYBoothColumnCoh85 R M)
      (ExactImage.regularAction a)).val
    let d := (actualSYCoherentCycle31 k
      (A:=actualSYBoothColumnCoh85 R M) (B:=actualSYBoothColumnCoh85 R M)
      (ExactImage.regularAction b)).val
    have hm := actualTableRawSumMul_at_to31 (SYtbl)
      (A:=ColObj) (B:=ColObj) (C:=ColObj) (zero_add (0:ℤ)) c d
    have hc : (SYtbl).m (zero_add (0:ℤ)) c d =
        (actualSYCoherentCycle31 k
          (A:=actualSYBoothColumnCoh85 R M) (B:=actualSYBoothColumnCoh85 R M)
          ((ExactImage.regularAction a).comp (ExactImage.regularAction b))).val :=
      actualSYCoherentCycle_compRaw85 k R (N:=actualSYBoothColumnCoh85 R M) (P:=actualSYBoothColumnCoh85 R M)
        (Q:=actualSYBoothColumnCoh85 R M) (ExactImage.regularAction b) (ExactImage.regularAction a)
    rw [hc] at hm
    exact hm.symm
  commutes' r := by
    unfold actualSYRegularRaw85
    rw [actualRegularAction_algMap85 k R M r, actualSYCoherentCycle_scalar31]
    change actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) 0
      (r • (actualSYCoherentCycle31 k (LinearMap.id : Col →ₗ[R] Col)).val) =
        algebraMap k (Y).T r
    rw [map_smul, actualSYCoherentCycle_rawId85, Algebra.algebraMap_eq_smul_one]
    rfl

theorem nativeBoothActualRegularGrade85 (a : Λ) :
    nativeBoothActualRegularCoeff85 k R M a ∈ (Y).W 0 := by
  change actualSYRegularRaw85 k R M a ∈ actualTableRawSumGrade31 (SYtbl) (ColObj) (ColObj) 0
  exact ⟨_,rfl⟩

theorem nativeBoothActualRegularClosed85 (a : Λ) :
    (Y).d (nativeBoothActualRegularCoeff85 k R M a) = 0 := by
  change actualTableRawSumD31 (SYtbl) (ColObj) (ColObj)
      (actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) 0
       (actualSYCoherentCycle31 k (ExactImage.regularAction a)).val) = 0
  let c := actualSYCoherentCycle31 k (A:=actualSYBoothColumnCoh85 R M)
    (B:=actualSYBoothColumnCoh85 R M) (ExactImage.regularAction a)
  have hc : ((SYtbl).hom (ColObj) (ColObj)).d 0 c.val = 0 := c.property
  rw [actualTableRawSumD_at31 (SYtbl)]
  change actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) (0+1) (((SYtbl).hom (ColObj) (ColObj)).d 0 c.val) = 0
  rw [hc,map_zero]

#print axioms nativeBoothActualRegularCoeff85
#print axioms nativeBoothActualRegularGrade85
#print axioms nativeBoothActualRegularClosed85
#print axioms actualSYCoherentCycle_compRaw85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
