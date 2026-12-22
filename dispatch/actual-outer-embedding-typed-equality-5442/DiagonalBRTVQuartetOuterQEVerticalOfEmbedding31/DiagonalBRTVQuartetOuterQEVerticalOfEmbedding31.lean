import HigherReconstruction.DiagonalBRTVActualQuartetStrictCompositeHZero31
import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! Recover the exact outer square from an equality of underlying
dg embeddings, before reducing any concrete H⁰ categories. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w
variable {k : Type u} [Field k]
variable {A B C : PointRecovery.Morita.Category.{u,v,w} k}

def quartetCompositeEmbedding31 (f : A.dg.Embedding B.dg) (g : B.dg.Embedding C.dg) :
    A.dg.Embedding C.dg :=
  let K := strictCompose31 (strictOfOriginalArrow31 g.arrow) (strictOfOriginalArrow31 f.arrow)
  { obj := g.obj ∘ f.obj
    arrow :=
      { f := K.map
        one := K.unit
        mul := K.comp
        quasi := fun X Y => (g.arrow.quasi (f.obj X) (f.obj Y)).comp (f.arrow.quasi X Y) } }

def quartetOuterQEVerticalOfEmbedding31
    (V : QuasiEquivalence A B) (L : QuasiEquivalence B C) (W : QuasiEquivalence A C)
    (e : W.toEmbedding = quartetCompositeEmbedding31 V.toEmbedding L.toEmbedding) :
    W.originalHZeroEquiv31.functor ≅ V.originalHZeroEquiv31.functor ⋙ L.originalHZeroEquiv31.functor :=
  let i : (quartetCompositeEmbedding31 V.toEmbedding L.toEmbedding).originalHZeroFunctor31 ≅
      V.originalHZeroEquiv31.functor ⋙ L.originalHZeroEquiv31.functor :=
    (quartetStrictCompositeHZero31
      (strictOfOriginalArrow31 V.toEmbedding.arrow) (strictOfOriginalArrow31 L.toEmbedding.arrow)).symm
  let e' := (W.originalHZeroEquiv31_functor).trans
    (congrArg (fun T : A.dg.Embedding C.dg => T.originalHZeroFunctor31) e)
  e'.symm ▸ i

#print axioms quartetCompositeEmbedding31
#print axioms quartetOuterQEVerticalOfEmbedding31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
