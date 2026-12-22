import HigherReconstruction.DiagonalBRTVDrinfeldGeneratedWordIso31

/-! A strict comparison of the same literal word construction also
preserves any specified target extension, including the Fold map,
if its actual lower source and chosen contractions are identical. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalTower (Chain)
universe u v w t
variable {k : Type u} [Field k] {X : Type w} {Y : Type t}
variable {L Q : Table.{u,v,w} k X} {M : Table.{u,v,t} k Y} {F : X → Y}

def strictDrinfeldTargetComp31
    (J : StrictConeFunctor31 L Q (fun x : X => x))
    (H : StrictConeFunctor31 Q M F) : StrictConeFunctor31 L M F where
  map A B := (H.map A B).comp (J.map A B)
  unit A := (congrArg ((H.map A A).app 0) (J.unit A)).trans (H.unit A)
  comp {A B C p q n} e f g := by
    change (H.map A C).app n ((J.map A C).app n (L.m e f g)) =
      M.m e ((H.map B C).app p ((J.map B C).app p f)) ((H.map A B).app q ((J.map A B).app q g))
    rw [J.comp,H.comp]

namespace ExactDrinfeldFreeModel31
variable {Acy : X → Prop} {Q P : ExactDrinfeldFreeModel31 L Acy}

theorem sameWordTargetStudy31 (e : StrictWordIso31 Q P) (hw : Q.ActuallyWordSpanned31)
    (G : StrictConeFunctor31 L M F)
    (ε : ∀ A, Acy A → (M.hom (F A) (F A)).X (-1))
    (E₁ : ExactDrinfeldStrictExtension31 Q.ingress G Q.epsilon ε)
    (E₂ : ExactDrinfeldStrictExtension31 P.ingress G P.epsilon ε)
    (A B : X) (n : ℤ) (x : (Q.dg.hom A B).X n) :
    (E₂.extension.map A B).app n ((e.forward.extension.map A B).app n x) =
      (E₁.extension.map A B).app n x := by
  let H := strictDrinfeldTargetComp31 e.forward.extension E₂.extension
  refine Q.maps_agree_of_actualWordSpanned31 H E₁.extension hw ?_ ?_ A B n x
  · intro U V r y
    change (E₂.extension.map U V).app r ((e.forward.extension.map U V).app r
      ((Q.ingress.map U V).app r y)) = (E₁.extension.map U V).app r ((Q.ingress.map U V).app r y)
    exact (congrArg ((E₂.extension.map U V).app r) (e.forward.onSource U V r y)).trans
      ((E₂.onSource U V r y).trans (E₁.onSource U V r y).symm)
  · intro U h
    change (E₂.extension.map U U).app (-1) ((e.forward.extension.map U U).app (-1)
      (Q.epsilon U h)) = (E₁.extension.map U U).app (-1) (Q.epsilon U h)
    exact (congrArg ((E₂.extension.map U U).app (-1)) (e.forward.onEpsilon U h)).trans
      ((E₂.onEpsilon U h).trans (E₁.onEpsilon U h).symm)

#print axioms strictDrinfeldTargetComp31
#print axioms sameWordTargetStudy31
end ExactDrinfeldFreeModel31
end HigherReconstruction.PointRecovery.Morita.Table
end
