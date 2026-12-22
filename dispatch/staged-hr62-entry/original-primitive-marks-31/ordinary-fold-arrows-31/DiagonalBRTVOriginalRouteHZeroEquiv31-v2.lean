import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import HigherReconstruction.DiagonalEnhancementCenter
import Mathlib.CategoryTheory.Equivalence

/-! The H⁰ equivalence of this very dg route, with all its forward
maps the original Hom-chain maps. This supplies a concrete meaning
for "the same Orlov route on H⁰", but no coker naturality by itself. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
open DiagonalClasses (cls onH onCycles)
universe u v w
variable {k : Type u} [Field k]
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

namespace Table.Embedding
variable {X Y : Type w} {L : Table.{u,v,w} k X} {M : Table.{u,v,w} k Y}

def originalHZeroFunctor31 (F : L.Embedding M) : OriginalHZeroObj31 L ⥤ OriginalHZeroObj31 M where
  obj X := ⟨F.obj X.val⟩
  map {X Y} f := F.mapH X.val Y.val f
  map_id X := by
    change onH (F.arrow.f X.val X.val) 0 (L.ident X.val) = M.ident (F.obj X.val)
    change cls (M.hom (F.obj X.val) (F.obj X.val)) 0
      (onCycles (F.arrow.f X.val X.val) 0 ⟨L.id X.val,L.closed X.val⟩) =
        cls (M.hom (F.obj X.val) (F.obj X.val)) 0 ⟨M.id (F.obj X.val),M.closed (F.obj X.val)⟩
    apply congrArg (cls (M.hom (F.obj X.val) (F.obj X.val)) 0)
    apply Subtype.ext
    exact F.arrow.one X.val
  map_comp f g := F.mapH_mul g f

theorem originalHZeroFunctor31_cycle (F : L.Embedding M) {U V : X} (x : L.ZMap U V 0) :
    (F.originalHZeroFunctor31).map
      (show (⟨U⟩ : OriginalHZeroObj31 L) ⟶ ⟨V⟩ from Table.degreeZero x) =
        Table.degreeZero (onCycles (F.arrow.f U V) 0 x) := rfl

#print axioms originalHZeroFunctor31
#print axioms originalHZeroFunctor31_cycle
end Table.Embedding

namespace QuasiEquivalence
variable {C D : Category.{u,v,w} k}

def originalHZeroEquiv31 (F : QuasiEquivalence C D) :
    Table.OriginalHZeroObj31 C.dg ≌ Table.OriginalHZeroObj31 D.dg := by
  let G := F.toEmbedding.originalHZeroFunctor31
  letI : G.IsEquivalence :=
    { full := ⟨fun {X Y} => (F.toEmbedding.mapH X.val Y.val).surjective⟩
      faithful := ⟨fun {X Y} => (F.toEmbedding.mapH X.val Y.val).injective⟩
      essSurj := ⟨fun Y => by
        obtain ⟨X,⟨m⟩⟩ := F.dense Y.val
        exact ⟨⟨X⟩,⟨Table.originalHZeroMatchIso31 D.dg m⟩⟩⟩ }
  exact G.asEquivalence

theorem originalHZeroEquiv31_functor (F : QuasiEquivalence C D) :
    (F.originalHZeroEquiv31).functor = F.toEmbedding.originalHZeroFunctor31 := rfl

#print axioms originalHZeroEquiv31
#print axioms originalHZeroEquiv31_functor
end QuasiEquivalence

namespace Route
def originalHZeroEquiv31 : {C D : Category.{u,v,w} k} → Route C D →
    (Table.OriginalHZeroObj31 C.dg ≌ Table.OriginalHZeroObj31 D.dg)
  | _,_,.forward F => F.originalHZeroEquiv31
  | _,_,.symm a => (originalHZeroEquiv31 a).symm
  | _,_,.trans a b => (originalHZeroEquiv31 a).trans (originalHZeroEquiv31 b)
#print axioms originalHZeroEquiv31
end Route
end HigherReconstruction.PointRecovery.Morita
end
