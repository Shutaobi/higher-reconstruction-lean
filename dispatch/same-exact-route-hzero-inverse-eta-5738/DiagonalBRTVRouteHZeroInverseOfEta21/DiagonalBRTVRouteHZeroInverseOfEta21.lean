import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! The inverse of the same original H⁰ route, with the original
Coker diagram read using the source unit of that equivalence. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Route
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {C D : Category.{u,v,w} k}

theorem originalHZeroSymmFunctor_eq21 (r : Route C D) :
    r.symm.originalHZeroEquiv31.functor = r.originalHZeroEquiv31.inverse := rfl

def originalHZeroInverseOfEta21 (r : Route C D)
    (q : Table.OriginalHZeroObj31 C.dg ⥤ Table.OriginalHZeroObj31 D.dg)
    (η : r.originalHZeroEquiv31.functor ≅ q) :
    q ⋙ r.symm.originalHZeroEquiv31.functor ≅ 𝟭 (Table.OriginalHZeroObj31 C.dg) := by
  change q ⋙ r.originalHZeroEquiv31.inverse ≅ 𝟭 _
  exact (Functor.isoWhiskerRight η.symm r.originalHZeroEquiv31.inverse) ≪≫
    r.originalHZeroEquiv31.unitIso.symm

#print axioms originalHZeroSymmFunctor_eq21
#print axioms originalHZeroInverseOfEta21
end HigherReconstruction.PointRecovery.Morita.Route
end
