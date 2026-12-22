import HigherReconstruction.DiagonalBRTVLiteralKoszulSecondBack31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31

/-! The actual two-term inverse to folding reads precisely as the
canonical coherent cokernel projection in the native SY model. This
is an ordinary readback on the *same* δ₁ and all literal closed arrows,
not a claimed dg Orlov construction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u
variable (k : Type u) [Field k] {I R : Type u} [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
set_option maxRecDepth 4300

def nativeKSecondToActualSY31 (hFirst : (s.nativeKoszulDerived31).IsEquivalence) :
    s.nativeKoszulSecondDerived31 ⥤ Table.OriginalHZeroObj31 (S).model.dg :=
  (s.nativeKoszulAfterPerf_equiv_of_first31 hFirst).inverse ⋙ actualSYReferenceSecondFunctor31 k

variable [Fintype I] {Q T : Z2.Label F}
private abbrev canonicalLiteralKTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => canonicalLiteralKTable31 k F

def literalKSecondActualSYAugIso31 (hFirst : (s.nativeKoszulDerived31).IsEquivalence)
    (Q : Z2.Label F) (a : Affine F) :
    (nativeKSecondToActualSY31 k s hFirst).obj (s.literalSecondK31 Q) ≅
      (actualSYReferenceLiteralCokerFunctor31 k s a).obj ⟨Q⟩ :=
  (actualSYReferenceSecondFunctor31 k).mapIso (s.literalKoszulSecondBackAugIso31 hFirst Q a)

theorem literalKSecondActualSYAug_naturality31 (hFirst : (s.nativeKoszulDerived31).IsEquivalence)
    (a : Affine F) (x : (ℒ).ZMap Q T 0) :
    (nativeKSecondToActualSY31 k s hFirst).map
        (s.qKoszulPerf31.map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x))) ≫
      (literalKSecondActualSYAugIso31 k s hFirst T a).hom =
    (literalKSecondActualSYAugIso31 k s hFirst Q a).hom ≫
      (actualSYReferenceLiteralCokerFunctor31 k s a).map
        (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x) := by
  let E := s.nativeKoszulAfterPerf_equiv_of_first31 hFirst
  let Θ := actualSYReferenceSecondFunctor31 k (R:=R)
  let g := s.qKoszulPerf31.map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x))
  let f := (qPerf31 R).map ((qAc R).map (s.literalKoszulCokChainR31 x))
  let dQ := (s.literalKoszulSecondBackAugIso31 hFirst Q a).hom
  let dT := (s.literalKoszulSecondBackAugIso31 hFirst T a).hom
  let Σ := actualSYReferenceLiteralCokerFunctor31 k s a
  let xx : (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ := Table.degreeZero x
  have hK : E.inverse.map g ≫ dT = dQ ≫ f :=
    s.literalKoszulSecondBackAug_naturality31 hFirst a x
  have hΘ : Θ.map (E.inverse.map g) ≫ Θ.map dT = Θ.map dQ ≫ Θ.map f := by
    rw [← Θ.map_comp, ← Θ.map_comp, hK]
  have hread : Θ.map f = Σ.map xx :=
    (actualSYReferenceSecondFunctor_coherentMap31 k (s.onLiteralClosedCoker31 x)).trans
      (actualSYReferenceLiteralCokerFunctor_read31 k s a x).symm
  change Θ.map (E.inverse.map g) ≫ Θ.map dT = Θ.map dQ ≫ Σ.map xx
  exact hΘ.trans (congrArg (fun v => Θ.map dQ ≫ v) hread)

#print axioms nativeKSecondToActualSY31
#print axioms literalKSecondActualSYAugIso31
#print axioms literalKSecondActualSYAug_naturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
