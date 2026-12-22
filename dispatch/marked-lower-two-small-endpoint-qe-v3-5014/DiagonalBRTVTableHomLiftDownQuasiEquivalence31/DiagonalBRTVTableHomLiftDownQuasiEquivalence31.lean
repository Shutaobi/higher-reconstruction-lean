import HigherReconstruction.DiagonalBRTVTableHomLiftDownArrow31
import HigherReconstruction.DiagonalBRTVTableHomLiftDownMatch31
import HigherReconstruction.DiagonalEnhancementRoute

/-! Lower a *direct* quasi-equivalence between Hom-lifts of two
specified small dg categories. Its original object map and underlying
essential-surjectivity witnesses are retained. There is no lowering
of a path with intrinsically large intermediate categories. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
universe u v w
variable {k : Type u} [Field k]

abbrev liftHomCategory31 (C : Category.{u,v,w} k) : Category.{u,v+1,w} k :=
  ⟨C.Obj, liftTable C.dg⟩

variable {C D : Category.{u,v,w} k} (G : QuasiEquivalence (liftHomCategory31 C) (liftHomCategory31 D))

def downLiftedQuasiEquivalence31 : QuasiEquivalence C D where
  toEmbedding := {
    obj := G.obj
    arrow := downArrow31
      (show (liftTable C.dg).Arrow (liftTable (D.dg.full G.obj)) from G.toEmbedding.arrow) }
  dense y := by
    obtain ⟨x,⟨m⟩⟩ := G.dense y
    exact ⟨x,⟨downMatch31 D.dg m⟩⟩

theorem downLiftedQuasiEquivalence_obj31 (x : C.Obj) :
    (downLiftedQuasiEquivalence31 G).obj x = G.obj x := rfl

#print axioms downLiftedQuasiEquivalence31
#print axioms downLiftedQuasiEquivalence_obj31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
