import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import HigherReconstruction.DiagonalEnhancementCenter

/-! An actual strict dg-table embedding acts on the corresponding
ordinary H⁰ categories. For a closed generator its image is read
from that same chain component, not from an arbitrary H⁰ assignment. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open DiagonalClasses (onH onH_cls onCycles)
universe u v w a
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
variable (F : L.Embedding M)

def originalHZeroEmbeddingFunctor31 : OriginalHZeroObj31 L ⥤ OriginalHZeroObj31 M where
  obj A := ⟨F.obj A.val⟩
  map {A B} f := F.mapH A.val B.val f
  map_id A := F.arrow.identity A.val
  map_comp {A B C} f g := F.mapH_mul g f

theorem originalHZeroEmbeddingFunctor31_hom_bijective (A B : OriginalHZeroObj31 L) :
    Function.Bijective (fun f : A ⟶ B => (originalHZeroEmbeddingFunctor31 F).map f) :=
  (F.mapH A.val B.val).bijective

theorem originalHZeroEmbeddingFunctor31_degreeZero {A B : S} (x : L.ZMap A B 0) :
    (originalHZeroEmbeddingFunctor31 F).map (show (⟨A⟩ : OriginalHZeroObj31 L) ⟶
      (⟨B⟩ : OriginalHZeroObj31 L) from degreeZero x) =
      degreeZero (onCycles (F.arrow.f A B) 0 x : M.ZMap (F.obj A) (F.obj B) 0) :=
  onH_cls (F.arrow.f A B) x

#print axioms originalHZeroEmbeddingFunctor31
#print axioms originalHZeroEmbeddingFunctor31_hom_bijective
#print axioms originalHZeroEmbeddingFunctor31_degreeZero
end HigherReconstruction.PointRecovery.Morita.Table
end
