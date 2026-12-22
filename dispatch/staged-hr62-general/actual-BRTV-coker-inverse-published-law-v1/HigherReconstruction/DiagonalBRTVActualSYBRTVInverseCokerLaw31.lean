import HigherReconstruction.DiagonalBRTVActualSYCokerDGRouteNormalization31

/-! BRTV Construction 2.52 gives the direction Sing→MF. Its published
description identifies H⁰ of that precise route as an inverse to the
ordinary same coker. Convert that inverse witness to the forward
normalization needed to read actual Entry and Coker. In particular a
second independent assumption asserting that the same Σ is an
equivalence is unnecessary once the named dg route and its inverse
normalization have actually been supplied. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

abbrev actualSYBRTVInverseDGRoute31 (F : P k I) (R : Type u) [CommRing R] [Algebra k R] :=
  Route (actualSYReferenceSingularity31 k (R:=R)).model (ordinary F).model

abbrev actualSYBRTVInverseCokerLaw31 (ψ : actualSYBRTVInverseDGRoute31 k F R) :=
  actualSYReferenceLiteralCokerFunctor31 k s a ⋙ ψ.originalHZeroEquiv31.functor ≅
    𝟭 (Table.OriginalHZeroObj31 (ordinary F).model.dg)

def actualSYBRTVNormalizationFromInverseCoker31
    (ψ : actualSYBRTVInverseDGRoute31 k F R)
    (h : actualSYBRTVInverseCokerLaw31 k s a ψ) :
    actualSYCokerDGRouteNormalization31 k s a ψ.symm := by
  let E := ψ.originalHZeroEquiv31
  let C := actualSYReferenceLiteralCokerFunctor31 k s a
  exact (Functor.leftUnitor E.inverse).symm ≪≫
    Functor.isoWhiskerRight h.symm E.inverse ≪≫
    Functor.associator C E.functor E.inverse ≪≫
    Functor.isoWhiskerLeft C E.unitIso.symm ≪≫
    Functor.rightUnitor C

theorem actualSYBRTVCokerEquivFromInverseLaw31
    (ψ : actualSYBRTVInverseDGRoute31 k F R)
    (h : actualSYBRTVInverseCokerLaw31 k s a ψ) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence := by
  let E := ψ.originalHZeroEquiv31
  let n : E.inverse ≅ actualSYReferenceLiteralCokerFunctor31 k s a :=
    actualSYBRTVNormalizationFromInverseCoker31 k s a ψ h
  exact Functor.isEquivalence_of_iso n

def actualSYBRTVOriginalOrlovOfInverseRoute31 (ψ : actualSYBRTVInverseDGRoute31 k F R) :
    Orlov s (actualSYReferenceSingularity31 k (R:=R)) (ordinary F) :=
  ⟨fun _ => ψ⟩

theorem actualSYBRTVOriginalOrlovOfInverseRoute_entry31
    (ψ : actualSYBRTVInverseDGRoute31 k F R)
    (h : actualSYBRTVInverseCokerLaw31 k s a ψ) :
    (actualSYBRTVOriginalOrlovOfInverseRoute31 k s ψ).Entry := by
  intro b Q
  exact actualSYCokerDGRoute_carriesEntry31 k s a ψ.symm
    (actualSYBRTVNormalizationFromInverseCoker31 k s a ψ h) Q

#print axioms actualSYBRTVNormalizationFromInverseCoker31
#print axioms actualSYBRTVCokerEquivFromInverseLaw31
#print axioms actualSYBRTVOriginalOrlovOfInverseRoute31
#print axioms actualSYBRTVOriginalOrlovOfInverseRoute_entry31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
