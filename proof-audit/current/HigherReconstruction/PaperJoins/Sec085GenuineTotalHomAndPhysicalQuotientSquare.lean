import HigherReconstruction.PaperJoins.Sec085ActualCanonicalRawTotalizedWorldAndStrictGradedReadEmbedding
import HigherReconstruction.HHPeriodDGDescent

/-! A genuine direct-sum chart determines maps on the total Hom group
from all its homogeneous pieces. This is not deducible for an arbitrary
old presentation, whose `DG.cohom` only compares one degree at a time.
No Drinfeld descent, object normalization, or Karoubi lifting is assumed
or inferred by this algebraic step. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
universe u v w s t
set_option autoImplicit false

/-- Mere spanning by homogeneous summands suffices; disjointness and
linearity of the two maps are not needed. -/
theorem actualAdditiveReadFromHomogeneousSpanning85
    {J : Type s} [DecidableEq J] {A : Type u} {B : Type v}
    [AddCommMonoid A] [AddCommMonoid B] {S : Type t}
    [SetLike S A] [AddSubmonoidClass S A] (p : J → S)
    (span : Function.Surjective (DirectSum.coeAddMonoidHom p))
    (f g : A →+ B) (h : ∀ i (z : p i), f z.val = g z.val) : f = g := by
  have e : f.comp (DirectSum.coeAddMonoidHom p) = g.comp (DirectSum.coeAddMonoidHom p) := by
    apply DirectSum.addHom_ext
    intro i z
    simpa only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of] using h i z
  ext x
  obtain ⟨y,rfl⟩ := span x
  exact DFunLike.congr_fun e y

/-- The literal old `Factors` equation, including inhomogeneous arrows;
the input squares are only on individual true Hⁿ classes. -/
theorem actualTotalFactorsFromEachHomogeneousSquare85
    {k : Type u} [Field k] {O : Type v} {U : Type w}
    {C V : HigherReconstruction.Periodic.Cat.{u} O}
    {D : HigherReconstruction.Periodic.Cat.{u} U} [Enriched k C]
    {f : O → U} (q : Functor C V id) (F : Functor C D f) (G : Functor V D f)
    (span : ∀ X Y, DirectSum.IsInternal (C.space k X Y))
    (h : ∀ X Y i (z : C.space k X Y i), G.map (q.map z.val) = F.map z.val) :
    Factors q F G := by
  intro X Y x
  have e := actualAdditiveReadFromHomogeneousSpanning85 (C.space k X Y)
    (span X Y).2 ((G.map (X:=X) (Y:=Y)).comp (q.map (X:=X) (Y:=Y)))
    (F.map (X:=X) (Y:=Y)) (h X Y)
  exact DFunLike.congr_fun e x

#print axioms actualAdditiveReadFromHomogeneousSpanning85
#print axioms actualTotalFactorsFromEachHomogeneousSquare85
end HigherReconstruction.Periodic.Cat

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {O : Type v} (T : Table.{u,u,v} k O)
set_option autoImplicit false

/-- In the actual totalization the old G is explicitly the direct sum
of T's cohomology rows, not a larger group merely containing each one.
This applies to a chosen Drinfeld/Kar dg table only if *that same* table
and its maps have been chosen as the source chart. -/
theorem actualNativeOldWorldCohomologicalHomIsInternal85 (X Y : O) :
    DirectSum.IsInternal ((actualNativeTableOldWorld85 T).G.space k X Y) :=
  (actualTableRawChains31 (actualTableHOnly31 T) (actualNativeTestHGradedDist31 T)).internal X Y

/-- In particular the actual full thick subcategory around the
specified column changes allowed objects, not their graded Hom. -/
theorem actualNativeFullSubcategoryHomIsInternal85 (P : O → Prop) (X Y : Subtype P) :
    DirectSum.IsInternal (((actualNativeTableOldWorld85 T).G.full P).space k X Y) :=
  actualNativeOldWorldCohomologicalHomIsInternal85 T X.val Y.val

#print axioms actualNativeOldWorldCohomologicalHomIsInternal85
#print axioms actualNativeFullSubcategoryHomIsInternal85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end