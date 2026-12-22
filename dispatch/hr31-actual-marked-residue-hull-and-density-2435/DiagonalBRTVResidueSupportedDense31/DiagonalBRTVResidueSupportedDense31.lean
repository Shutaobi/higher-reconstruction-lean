import HigherReconstruction.DiagonalBRTVSingHull
import HigherReconstruction.DiagonalGraphSingleton

/-! Generation is internal to the actual full supported dg category,
not merely membership in an ambient hull. The representability tests
in each cone step are restricted to the same literal full cut. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Category
universe u v w
variable {k : Type u} [Field k] (C : Category.{u,v,w} k) (K : C.Obj)

theorem hull_generated_inside31 (X : (C.hull K).Obj) :
    (C.hull K).dg.Hull (⟨K,Table.Hull.base⟩ : (C.hull K).Obj) X := by
  obtain ⟨X,h⟩ := X
  induction h with
  | base => exact .base
  | @summand X Y n g h ih =>
    let Y' : (C.hull K).Obj := ⟨Y,h⟩
    let X' : (C.hull K).Obj := ⟨X,.summand g h⟩
    have g' : (C.hull K).dg.GrSplit X' Y' n := g
    exact .summand g' ih
  | @cone X Y Z e h j ih jh =>
    let X' : (C.hull K).Obj := ⟨X,h⟩
    let Y' : (C.hull K).Obj := ⟨Y,j⟩
    let Z' : (C.hull K).Obj := ⟨Z,.cone e h j⟩
    have e' : (C.hull K).dg.IsCone X' Y' Z' := by
      obtain ⟨a,ha⟩ := e
      exact ⟨⟨a.f,a.i,a.h,a.dh⟩,fun V => ha V.val⟩
    exact .cone e' ih jh

#print axioms hull_generated_inside31
end HigherReconstruction.PointRecovery.Morita.Category

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)

abbrev originalResidueInSupport31 : S.supported.Obj :=
  ⟨S.residue,Table.Hull.base⟩

theorem originalResidue_generates_own_support31 (X : S.supported.Obj) :
    S.supported.dg.Hull (originalResidueInSupport31 S) X :=
  Category.hull_generated_inside31 S.model S.residue X

def originalResidueFullSingleton31 :
    (Table.single (S.supported.dg.atLabel (originalResidueInSupport31 S))).Embedding
      S.supported.dg where
  obj _ := originalResidueInSupport31 S
  arrow := Table.identity _

theorem originalResidueFullSingleton_bij31 (n : ℤ) :
    Function.Bijective ((originalResidueFullSingleton31 S).push () () n) :=
  Function.bijective_id

#print axioms originalResidue_generates_own_support31
#print axioms originalResidueFullSingleton_bij31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
