import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import HigherReconstruction.DiagonalMoritaTransport

/-! For the selected arrow's comparison it is sufficient to have
actual chain maps, the unit, and product of closed degree-zero arrows.
Bijective cohomology maps and full graded strict composition are not
used to descend this data to H⁰. This does not supply the maps into a
particular table. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open DiagonalTower (Chain)
open DiagonalClasses (cls exacts onH onH_cls onCycles)
universe u v w a
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
variable (L : Table.{u,v,w} k S) (M : Table.{u,v,a} k T)

structure ClosedHZeroReadback31 where
  obj : S → T
  chain (A B : S) : Chain (L.hom A B) (M.hom (obj A) (obj B))
  one (A : S) : (chain A A).app 0 (L.id A) = M.id (obj A)
  mulZero {A B C : S} (x : L.ZMap B C 0) (y : L.ZMap A B 0) :
    (chain A C).app 0 (L.m (zero_add (0:ℤ)) x.val y.val) =
      M.m (zero_add (0:ℤ)) ((chain B C).app 0 x.val) ((chain A B).app 0 y.val)

variable {L M}
variable (E : ClosedHZeroReadback31 L M)

theorem closedHZeroReadback31_one (A : S) :
    onH (E.chain A A) 0 (L.ident A) = M.ident (E.obj A) :=
  congrArg (cls (M.hom (E.obj A) (E.obj A)) 0) (Subtype.ext (E.one A))

theorem closedHZeroReadback31_comp {A B C : S} (x : L.Hom B C 0) (y : L.Hom A B 0) :
    onH (E.chain A C) 0 (L.comp (zero_add (0:ℤ)) x y) =
      M.comp (zero_add (0:ℤ)) (onH (E.chain B C) 0 x) (onH (E.chain A B) 0 y) := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  rw [comp_cls,onH_cls,onH_cls,onH_cls,comp_cls]
  exact congrArg (cls (M.hom (E.obj A) (E.obj C)) 0) (Subtype.ext (E.mulZero x y))

def closedHZeroReadbackFunctor31 : OriginalHZeroObj31 L ⥤ OriginalHZeroObj31 M where
  obj A := ⟨E.obj A.val⟩
  map {A B} z := onH (E.chain A.val B.val) 0 z
  map_id A := closedHZeroReadback31_one E A.val
  map_comp {A B C} z q := closedHZeroReadback31_comp E q z

theorem closedHZeroReadbackFunctor31_class {A B : S} (z : L.ZMap A B 0) :
    (closedHZeroReadbackFunctor31 E).map
      (show (⟨A⟩ : OriginalHZeroObj31 L) ⟶ (⟨B⟩ : OriginalHZeroObj31 L) from degreeZero z) =
      degreeZero (onCycles (E.chain A B) 0 z : M.ZMap (E.obj A) (E.obj B) 0) :=
  onH_cls (E.chain A B) z

/-- Existing embeddings supply the smaller data, but are not required
for any of the conclusions above. -/
def closedHZeroReadbackOfEmbedding31 (D : L.Embedding M) : ClosedHZeroReadback31 L M where
  obj := D.obj
  chain := D.arrow.f
  one := D.arrow.one
  mulZero x y := D.arrow.mul (zero_add (0:ℤ)) x.val y.val

#print axioms closedHZeroReadback31_one
#print axioms closedHZeroReadback31_comp
#print axioms closedHZeroReadbackFunctor31
#print axioms closedHZeroReadbackFunctor31_class
#print axioms closedHZeroReadbackOfEmbedding31
end HigherReconstruction.PointRecovery.Morita.Table
end
