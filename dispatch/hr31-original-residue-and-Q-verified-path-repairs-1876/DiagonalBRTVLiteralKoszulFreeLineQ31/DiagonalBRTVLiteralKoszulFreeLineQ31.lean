import HigherReconstruction.DiagonalBRTVLiteralKoszulQAug31
import HigherReconstruction.DiagonalBRTVLiteralFreeLineCoker31
import HigherReconstruction.DiagonalBRTVSYStalkFreeLineContraction31
import HigherReconstruction.DiagonalBRTVOriginalProjectionCategory31

/-!
The original rank-one R-stalk with zero h is isomorphic, in the genuine
first K-localization, to the actual two-band K module furnished by the
literal rank-one factor. The isomorphism is its own augmentation followed
by the exact original ordinary cokernel isomorphism; no new marks.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
local notation "Q₀" => Z2.freeLineLabel31 F
local notation "C₀" => s.entryCok (Z2.freeLineFactor31 F)
local notation "R₀" => SYStalk.FreeLineContraction31.freeLine R

def literalKoszulFreeLineCohIso31 :
    (⟨C₀⟩ : OriginalCohCat31 R) ≅ ⟨R₀⟩ where
  hom := (s.freeLineEntryIso31).toLinearMap
  inv := (s.freeLineEntryIso31).symm.toLinearMap
  hom_inv_id := LinearMap.ext (s.freeLineEntryIso31).symm_apply_apply
  inv_hom_id := LinearMap.ext (s.freeLineEntryIso31).apply_symm_apply

def literalKoszulFreeLineQIso31 (a : Affine F) :
    (KoszulBounded31.q31 F).obj (literalKoszulObj31 Q₀) ≅
      (KoszulBounded31.q31 F).obj (nativeKoszulObj31 s (object R₀)) :=
  (literalKoszulQAugIso31 s Q₀ a).trans
    ((OriginalCohCat31.stalkFunctor31 R ⋙ nativeKoszulFunctor31 s ⋙ KoszulBounded31.q31 F).mapIso
      (literalKoszulFreeLineCohIso31 s))

#print axioms literalKoszulFreeLineCohIso31
#print axioms literalKoszulFreeLineQIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
