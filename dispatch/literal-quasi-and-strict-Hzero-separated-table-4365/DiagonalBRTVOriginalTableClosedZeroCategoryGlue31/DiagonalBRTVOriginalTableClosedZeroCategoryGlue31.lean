import HigherReconstruction.DiagonalBRTVOriginalTableClosedHZeroReadback31

/-! Build the original degree-zero category functor from strictly
closed representatives, and consume literal IsIso data through a
generic checked class calculation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open DiagonalClasses (onCycles)
universe u v w a b z
variable {k : Type u} [Field k] {S : Type w} {T : Type a} {C : Type b} [Category.{z} C]
variable (L : Table.{u,v,w} k S) (M : Table.{u,v,a} k T)

def originalFunctor_of_strictClosedZero31 (obj : C → S)
    (F : ∀ {X Y : C}, (X ⟶ Y) → L.ZMap (obj X) (obj Y) 0)
    (hId : ∀ (X : C), F (𝟙 X) = ⟨L.id (obj X),L.closed (obj X)⟩)
    (hComp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      F (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (F g) (F f)) :
    C ⥤ OriginalHZeroObj31 L where
  obj X := ⟨obj X⟩
  map f := degreeZero (F f)
  map_id X := congrArg degreeZero (hId X)
  map_comp f g := (congrArg degreeZero (hComp f g)).trans (L.comp_cls (zero_add (0:ℤ)) (F g) (F f)).symm

theorem closedHZeroReadbackFunctor_classIsIso31 (E : ClosedHZeroReadback31 L M) {A B : S}
    (z : L.ZMap A B 0) (h : M.Invertible (degreeZero (onCycles (E.chain A B) 0 z))) :
    IsIso ((closedHZeroReadbackFunctor31 E).map
      (show (⟨A⟩ : OriginalHZeroObj31 L) ⟶ ⟨B⟩ from degreeZero z)) := by
  rw [closedHZeroReadbackFunctor31_class]
  exact (originalHZero_isIso_iff31 M (A:=E.obj A) (B:=E.obj B) _).mpr h

#print axioms originalFunctor_of_strictClosedZero31
#print axioms closedHZeroReadbackFunctor_classIsIso31
end HigherReconstruction.PointRecovery.Morita.Table
end
