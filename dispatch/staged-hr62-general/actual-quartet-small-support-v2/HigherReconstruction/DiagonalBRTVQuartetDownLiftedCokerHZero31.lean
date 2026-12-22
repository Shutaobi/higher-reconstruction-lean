import HigherReconstruction.DiagonalBRTVRouteViaCommonQuartet31
import HigherReconstruction.DiagonalBRTVQuartetCokerVerticalIso31
import HigherReconstruction.DiagonalBRTVTableHomLiftOriginalHZeroSquare31

/-! Paste four literal directed lowerings before instantiating the
original small tables. All four H⁰ edge squares are the exact grade
conjugation of their given strict dg maps. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w
variable {k : Type u} [Field k]
variable {W B P Y M : PointRecovery.Morita.Category.{u,v,w} k}

def quartetDownLiftedCokerHZero31
    (L : QuasiEquivalence (liftHomCategory31 W) (liftHomCategory31 Y))
    (J : QuasiEquivalence (liftHomCategory31 W) (liftHomCategory31 B))
    (G : QuasiEquivalence (liftHomCategory31 P) (liftHomCategory31 B))
    (H : QuasiEquivalence (liftHomCategory31 P) (liftHomCategory31 M)) :
    ((Route.viaCommonQuartet31 (downLiftedQuasiEquivalence31 L) (downLiftedQuasiEquivalence31 J)
      (downLiftedQuasiEquivalence31 G) (downLiftedQuasiEquivalence31 H)).symm).originalHZeroEquiv31.functor ⋙
        liftOriginalHZeroFunctor31 Y.dg ≅
    liftOriginalHZeroFunctor31 M.dg ⋙
      ((Route.viaCommonQuartet31 L J G H).symm).originalHZeroEquiv31.functor :=
  quartetCokerVerticalIso31
    (downLiftedQuasiEquivalence31 L).originalHZeroEquiv31
    (downLiftedQuasiEquivalence31 J).originalHZeroEquiv31
    (downLiftedQuasiEquivalence31 G).originalHZeroEquiv31
    (downLiftedQuasiEquivalence31 H).originalHZeroEquiv31
    L.originalHZeroEquiv31 J.originalHZeroEquiv31 G.originalHZeroEquiv31 H.originalHZeroEquiv31
    (liftOriginalHZeroFunctor31 W.dg) (liftOriginalHZeroFunctor31 B.dg) (liftOriginalHZeroFunctor31 P.dg)
    (liftOriginalHZeroFunctor31 Y.dg) (liftOriginalHZeroFunctor31 M.dg)
    (downLiftedQuasiEquivalence_originalHZeroSquare31 L)
    (downLiftedQuasiEquivalence_originalHZeroSquare31 J)
    (downLiftedQuasiEquivalence_originalHZeroSquare31 G)
    (downLiftedQuasiEquivalence_originalHZeroSquare31 H)

#print axioms quartetDownLiftedCokerHZero31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
