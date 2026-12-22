import HigherReconstruction.DiagonalBRTVKellerActualDenseField31
import HigherReconstruction.DiagonalWalkActualStandard31

/-! Supply the exact actual-Walk density input from the published
split-generation result on the same all-degree raw restriction.
The generation and choice of the marked framed object are internal. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open Table.Graph Table.Walk

universe u v
variable {k : Type u} [Field k]

def LiteralKellerGeneratedRaw31 (k : Type u) [Field k] : Prop :=
  ∀ {C : Category.{u,max u v,(max u v)+1} k} {U : DiagonalDGA.Algebra.{u,max u v} k}
    (F : (Table.single U).Embedding C.dg) (q : Total F),
    (∀ X : C.Obj, C.dg.Hull (F.obj ()) X) →
    ∀ r : ℤ, Function.Bijective (actualWalkPullH31 (A:=F) q r)

theorem literalKellerDense_of_generatedRaw31
    (published : LiteralKellerGeneratedRaw31.{u,v} k) :
    LiteralKellerDense31.{u,v} k := by
  intro A _ p φ K U F q h
  exact published F q (framedActualKellerGeneration31 φ K F h)

theorem actualWalkPanels_generatedRaw_dense31
    (Bs : ∀ C : Category.{u,max u v,0} k, ActualWalkBracket31 C.dg)
    (Bl : ∀ C : Category.{u,max u v,(max u v)+1} k, ActualWalkBracket31 C.dg)
    (Ks : LiteralKellerSameSize31.{u,v,0} k)
    (Kl : LiteralKellerSameSize31.{u,v,(max u v)+1} k)
    (Ka : LiteralKellerAcrossRight31.{u,v,(max u v)+1} k)
    (published : LiteralKellerGeneratedRaw31.{u,v} k) :
    (actualWalkPanels31 Bs Bl Ks Kl Ka).LiteralDenseByGeneration31 := by
  intro C U F q gen
  exact actualWalkFullMap31_bij (Bs (solo U)) (Bl C) q (published F q gen)

#print axioms literalKellerDense_of_generatedRaw31
#print axioms actualWalkPanels_generatedRaw_dense31
end HigherReconstruction.PointRecovery.Morita.Hoch
