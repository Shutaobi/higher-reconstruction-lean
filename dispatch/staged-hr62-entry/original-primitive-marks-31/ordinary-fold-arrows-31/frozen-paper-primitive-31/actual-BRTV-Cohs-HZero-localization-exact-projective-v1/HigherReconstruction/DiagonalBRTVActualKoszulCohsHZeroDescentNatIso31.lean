import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroStrictRepresentatives31
import Mathlib.CategoryTheory.Whiskering

/-! To compare functors out of actual H⁰(Cohs), it is sufficient to know a natural isomorphism for the entire genuine strict category. Every H⁰ arrow is represented by a strict K map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u v w
variable {k I : Type u} [Field k] {F : P k I}

def actualKoszulCohsHZero_descentNatIso31 {D : Type w} [CategoryTheory.Category.{v} D]
    (G H : Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F) ⥤ D)
    (e : actualKoszulCohsStrictToHZero31 F ⋙ G ≅ actualKoszulCohsStrictToHZero31 F ⋙ H) :
    G ≅ H :=
  NatIso.ofComponents (fun X => e.app X.val) (by
    intro X Y f
    obtain ⟨g,hg⟩ := actualKoszulCohsHZero_strictClassSurj31 (A:=X.val) (B:=Y.val) f
    change (actualKoszulCohsStrictToHZero31 F).map g = f at hg
    change G.map f ≫ (e.app Y.val).hom = (e.app X.val).hom ≫ H.map f
    rw [← hg]
    exact e.hom.naturality g)

#print axioms actualKoszulCohsHZero_descentNatIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
