import HigherReconstruction.DiagonalBRTVOriginalTableHZeroLinear31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31
import HigherReconstruction.DiagonalBRTVLiteralCokerScalar31

/-! The already verified concrete Σ is additive and k-linear. This
uses the same original Fibre and the actual canonical SY projection
on every closed literal matrix, not a linearity assumption. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (cls exacts)
universe u v w v₁ w₁
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxRecDepth 4300

private abbrev canonicalLinearLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => canonicalLinearLiteralTable31 k F
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
local notation "CokerFun" => actualSYReferenceLiteralCokerFunctor31 k s

private theorem canonicalLiteralCokerHom_sub31 (a : Affine F) (x y : (ℒ).Hom Q T 0) :
    actualSYReferenceLiteralCokerHom31 k s (x-y) =
       actualSYReferenceLiteralCokerHom31 k s x - actualSYReferenceLiteralCokerHom31 k s y := by
  obtain ⟨f,rfl⟩ := (exacts ((ℒ).hom Q T) 0).mkQ_surjective x
  obtain ⟨g,rfl⟩ := (exacts ((ℒ).hom Q T) 0).mkQ_surjective y
  rw [← map_sub (cls ((ℒ).hom Q T) 0) f g]
  rw [actualSYReferenceLiteralCokerHom_cls31 k s a, actualSYReferenceLiteralCokerHom_cls31 k s a,
    actualSYReferenceLiteralCokerHom_cls31 k s a]
  rw [s.onLiteralClosedCoker_sub31, map_sub]

private theorem add_of_sub_abelian31 {M : Type v₁} {N : Type w₁} [AddCommGroup M] [AddCommGroup N]
    (f : M → N) (h : ∀ x y, f (x-y) = f x - f y) (x y : M) :
    f (x+y) = f x + f y := by
  have e := h (x+y) y
  rw [add_sub_cancel_right] at e
  exact (eq_sub_iff_add_eq.mp e).symm

/-- The operation is formed over two abstract preadditive categories.
Specializing the proposition fixes both Hom structures before the
trusted raw quotient subtraction proof is used. -/
private def preservesPreadditiveSub31 {C : Type v} {D : Type w}
    [Category.{v₁} C] [Category.{w₁} D] [Preadditive C] [Preadditive D] (G : C ⥤ D) : Prop :=
  ∀ (A B : C) (x y : A ⟶ B), G.map (x-y) = G.map x - G.map y

private theorem functorAdditive_of_preadditiveSub31 {C : Type v} {D : Type w}
    [Category.{v₁} C] [Category.{w₁} D] [Preadditive C] [Preadditive D] (G : C ⥤ D)
    (h : preservesPreadditiveSub31 G) : G.Additive where
  map_add {A B x y} :=
    add_of_sub_abelian31 (G.map (X:=A) (Y:=B)) (h A B) x y

private theorem actualSYReferenceLiteralCokerFunctor_mapSub31 (a : Affine F) :
    preservesPreadditiveSub31 ((CokerFun) a) := by
  intro A B x y
  exact canonicalLiteralCokerHom_sub31 k s a (Q:=A.val) (T:=B.val) x y

theorem actualSYReferenceLiteralCokerHom_smul31 (a : Affine F) (r : k) (x : (ℒ).Hom Q T 0) :
    actualSYReferenceLiteralCokerHom31 k s (r • x) =
       r • actualSYReferenceLiteralCokerHom31 k s x := by
  obtain ⟨f,rfl⟩ := (exacts ((ℒ).hom Q T) 0).mkQ_surjective x
  rw [← map_smul (cls ((ℒ).hom Q T) 0) r f]
  rw [actualSYReferenceLiteralCokerHom_cls31 k s a, actualSYReferenceLiteralCokerHom_cls31 k s a]
  exact (congrArg ((S).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down))
    (s.onLiteralClosedCoker_smul31 r f)).trans
    ((S).coh.scalar (M:=s.entryCok Q.down) (N:=s.entryCok T.down) r (s.onLiteralClosedCoker31 f))

instance actualSYReferenceLiteralCokerFunctor_additive31 (a : Affine F) :
    ((CokerFun) a).Additive :=
  functorAdditive_of_preadditiveSub31 ((CokerFun) a)
    (actualSYReferenceLiteralCokerFunctor_mapSub31 k s a)

instance actualSYReferenceLiteralCokerFunctor_linear31 (a : Affine F) :
    ((CokerFun) a).Linear k where
  map_smul {Q T} x r :=
    actualSYReferenceLiteralCokerHom_smul31 k s a (Q:=Q.val) (T:=T.val) r x

def actualSYLiteralCokerEquiv31 (a : Affine F) (hCokerEquiv : ((CokerFun) a).IsEquivalence) :
    Table.OriginalHZeroObj31 (ℒ) ≌ Table.OriginalHZeroObj31 (S).model.dg := by
  letI := hCokerEquiv
  exact ((CokerFun) a).asEquivalence

#print axioms actualSYReferenceLiteralCokerFunctor_mapSub31
#print axioms actualSYReferenceLiteralCokerHom_smul31
#print axioms actualSYReferenceLiteralCokerFunctor_additive31
#print axioms actualSYReferenceLiteralCokerFunctor_linear31
#print axioms actualSYLiteralCokerEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
