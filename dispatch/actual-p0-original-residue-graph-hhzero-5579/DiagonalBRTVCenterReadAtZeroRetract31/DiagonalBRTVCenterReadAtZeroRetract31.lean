import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import HigherReconstruction.DiagonalEnhancementCenter

/-! A literal evaluation of an ordinary center at an actual
degree-zero retract. This applies to HH⁰ actions, without asserting
that an ordinary center element or one evaluation determines HH⁰. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Center
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable (z : L.Center) {X Y : S}
variable (i : L.Hom X Y 0) (p : L.Hom Y X 0)

theorem value_of_zero_retract31 (h : L.comp (zero_add (0 : ℤ)) p i = L.ident X) :
    z.val X = L.comp (zero_add (0 : ℤ)) p (L.comp (zero_add (0 : ℤ)) (z.val Y) i) := by
  let A : Table.OriginalHZeroObj31 L := ⟨X⟩
  let B : Table.OriginalHZeroObj31 L := ⟨Y⟩
  let j : A ⟶ B := i
  let r : B ⟶ A := p
  let a : A ⟶ A := z.val X
  let b : B ⟶ B := z.val Y
  have hr : j ≫ r = 𝟙 A := h
  have hn : j ≫ b = a ≫ j := z.natural i
  change a = (j ≫ b) ≫ r
  calc
    a = a ≫ 𝟙 A := (CategoryTheory.Category.comp_id a).symm
    _ = a ≫ (j ≫ r) := congrArg (fun f => a ≫ f) hr.symm
    _ = (a ≫ j) ≫ r := (CategoryTheory.Category.assoc a j r).symm
    _ = _ := congrArg (fun f => f ≫ r) hn.symm

theorem sandwich_at_zero_retract31 :
    L.comp (zero_add (0 : ℤ)) i (L.comp (zero_add (0 : ℤ)) (z.val X) p) =
      L.comp (zero_add (0 : ℤ)) (z.val Y) (L.comp (zero_add (0 : ℤ)) i p) := by
  let A : Table.OriginalHZeroObj31 L := ⟨X⟩
  let B : Table.OriginalHZeroObj31 L := ⟨Y⟩
  let j : A ⟶ B := i
  let r : B ⟶ A := p
  let a : A ⟶ A := z.val X
  let b : B ⟶ B := z.val Y
  have hn : j ≫ b = a ≫ j := z.natural i
  change (r ≫ a) ≫ j = (r ≫ j) ≫ b
  calc
    (r ≫ a) ≫ j = r ≫ (a ≫ j) := CategoryTheory.Category.assoc r a j
    _ = r ≫ (j ≫ b) := congrArg (fun f => r ≫ f) hn.symm
    _ = _ := (CategoryTheory.Category.assoc r j b).symm

#print axioms value_of_zero_retract31
#print axioms sandwich_at_zero_retract31
end HigherReconstruction.PointRecovery.Morita.Table.Center
end
