import HigherReconstruction.DiagonalBRTVQuartetCokerVerticalIso31
import HigherReconstruction.DiagonalBRTVRouteViaCommonQuartet31
import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! Paste only the actual ordinary squares, with identity functors at
both common endpoint tables. Unitors and route parsing are abstract. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w
variable {k : Type u} [Field k]
variable {W₀ B₀ P₀ W B P Y M : PointRecovery.Morita.Category.{u,v,w} k}

def quartetRouteCokerVerticalSameEnds31
    (L₀ : QuasiEquivalence W₀ Y) (J₀ : QuasiEquivalence W₀ B₀)
    (G₀ : QuasiEquivalence P₀ B₀) (H₀ : QuasiEquivalence P₀ M)
    (L : QuasiEquivalence W Y) (J : QuasiEquivalence W B)
    (G : QuasiEquivalence P B) (H : QuasiEquivalence P M)
    (A : QuasiEquivalence W₀ W) (C : QuasiEquivalence B₀ B) (D : QuasiEquivalence P₀ P)
    (hl : L₀.originalHZeroEquiv31.functor ≅ A.originalHZeroEquiv31.functor ⋙ L.originalHZeroEquiv31.functor)
    (hj : J₀.originalHZeroEquiv31.functor ⋙ C.originalHZeroEquiv31.functor ≅
      A.originalHZeroEquiv31.functor ⋙ J.originalHZeroEquiv31.functor)
    (hg : G₀.originalHZeroEquiv31.functor ⋙ C.originalHZeroEquiv31.functor ≅
      D.originalHZeroEquiv31.functor ⋙ G.originalHZeroEquiv31.functor)
    (hh : H₀.originalHZeroEquiv31.functor ≅ D.originalHZeroEquiv31.functor ⋙ H.originalHZeroEquiv31.functor) :
    ((Route.viaCommonQuartet31 L₀ J₀ G₀ H₀).symm).originalHZeroEquiv31.functor ≅
      ((Route.viaCommonQuartet31 L J G H).symm).originalHZeroEquiv31.functor :=
  let a := A.originalHZeroEquiv31.functor
  let c := C.originalHZeroEquiv31.functor
  let d := D.originalHZeroEquiv31.functor
  let t := quartetCokerVerticalIso31
    L₀.originalHZeroEquiv31 J₀.originalHZeroEquiv31 G₀.originalHZeroEquiv31 H₀.originalHZeroEquiv31
    L.originalHZeroEquiv31 J.originalHZeroEquiv31 G.originalHZeroEquiv31 H.originalHZeroEquiv31
    a c d (𝟭 (Table.OriginalHZeroObj31 Y.dg)) (𝟭 (Table.OriginalHZeroObj31 M.dg))
    (Functor.rightUnitor L₀.originalHZeroEquiv31.functor ≪≫ hl) hj hg
    (Functor.rightUnitor H₀.originalHZeroEquiv31.functor ≪≫ hh)
  (Functor.rightUnitor _).symm ≪≫ t ≪≫ Functor.leftUnitor _

#print axioms quartetRouteCokerVerticalSameEnds31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
