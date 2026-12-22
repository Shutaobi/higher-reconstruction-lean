import HigherReconstruction.DiagonalBRTVTableHomLiftOriginalHZero31
import HigherReconstruction.DiagonalBRTVTableHomLiftDownQuasiEquivalence31

/-! The ordinary functors of the very same direct lifted dg comparison
before and after explicit lowering. This square is proven on every
arrow, by the all-degree component conjugation, not just on objects. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {C D : PointRecovery.Morita.Category.{u,v,w} k}
variable (G : QuasiEquivalence (liftHomCategory31 C) (liftHomCategory31 D))
set_option maxRecDepth 4300

def downLiftedQuasiEquivalence_originalHZeroSquare31 :
    (downLiftedQuasiEquivalence31 G).originalHZeroEquiv31.functor ⋙ liftOriginalHZeroFunctor31 D.dg ≅
      liftOriginalHZeroFunctor31 C.dg ⋙ G.originalHZeroEquiv31.functor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    simpa only [Iso.refl_hom, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] using
      downChain_onH_liftGrade31 (G.toEmbedding.arrow.f A.val B.val) 0 f)

#print axioms downLiftedQuasiEquivalence_originalHZeroSquare31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
