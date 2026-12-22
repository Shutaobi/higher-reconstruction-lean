import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerLinear31
import HigherReconstruction.DiagonalBRTVProjectionHZeroTransport31

/-! For one fixed affine hypersurface chart choose the exact literal
MF dg table as the computational singularity model, and *construct*
its canonical coherent projection using the inverse of the actual
cokernel equivalence Σ. The input hCokerEquiv is the named EP Thm. 2.7 assertion
for this particular functor; neither k-linearity nor ordinary maps
are further assumptions. No comparison to an arbitrary old S. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (hCokerEquiv : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence)
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
private abbrev canonicalFixedLiteralModel31 (F : P k I) :
    PointRecovery.Morita.Category.{u,u,u+1} k := (ordinary F).model
local notation "C" => canonicalFixedLiteralModel31 k F
local notation "E" => actualSYLiteralCokerEquiv31 k s a hCokerEquiv
set_option maxRecDepth 4300

private abbrev canonicalSYCoherentHZeroObj31 (k : Type u) [Field k]
    {R : Type u} [CommRing R] [Algebra k R] (A : Coh R) :
    Table.OriginalHZeroObj31 (actualSYReferenceSingularity31 k (R:=R)).model.dg :=
  ⟨(actualSYReferenceSingularity31 k (R:=R)).coh.atModule A⟩

private theorem canonicalSigmaInverse_additive31 : (E).inverse.Additive := by
  let e := E
  letI : e.functor.Additive := actualSYReferenceLiteralCokerFunctor_additive31 k s a
  exact CategoryTheory.Equivalence.inverse_additive e

private theorem canonicalSigmaInverse_linear31 : (E).inverse.Linear k := by
  let e := E
  letI : e.functor.Linear k := actualSYReferenceLiteralCokerFunctor_linear31 k s a
  exact CategoryTheory.Equivalence.inverseLinear k e

def actualLiteralCanonicalProjection31 : Projection R (C) := by
  let G : Table.OriginalHZeroObj31 (S).model.dg ⥤ Table.OriginalHZeroObj31 (C).dg := (E).inverse
  letI : G.Additive := canonicalSigmaInverse_additive31 k s a hCokerEquiv
  letI : G.Linear k := canonicalSigmaInverse_linear31 k s a hCokerEquiv
  exact Projection.postcomposeExactHZero31 (S).coh G

def actualLiteralCanonicalSingularity31 : Singularity k R :=
  ⟨(C), actualLiteralCanonicalProjection31 k s a hCokerEquiv⟩

theorem actualLiteralCanonicalProjection_read31 {A B : Coh R} (f : A.M →ₗ[R] B.M) :
    (actualLiteralCanonicalSingularity31 k s a hCokerEquiv).coh.fromMap (M:=A) (N:=B) f =
      (E).inverse.map (show canonicalSYCoherentHZeroObj31 k A ⟶ canonicalSYCoherentHZeroObj31 k B
        from (S).coh.fromMap (M:=A) (N:=B) f) := by
  let G : Table.OriginalHZeroObj31 (S).model.dg ⥤ Table.OriginalHZeroObj31 (C).dg := (E).inverse
  letI : G.Additive := canonicalSigmaInverse_additive31 k s a hCokerEquiv
  letI : G.Linear k := canonicalSigmaInverse_linear31 k s a hCokerEquiv
  exact Projection.postcomposeExactHZero_fromMap31 (S).coh G f

def actualLiteralCanonicalProjection_CokUnit31 (Q : Z2.Label F) :
    (⟨Q⟩ : Table.OriginalHZeroObj31 (C).dg) ≅
      ⟨(actualLiteralCanonicalSingularity31 k s a hCokerEquiv).coh.atModule (s.entryCok Q.down)⟩ :=
  (E).unitIso.app ⟨Q⟩

#print axioms actualLiteralCanonicalProjection31
#print axioms actualLiteralCanonicalSingularity31
#print axioms actualLiteralCanonicalProjection_read31
#print axioms actualLiteralCanonicalProjection_CokUnit31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
