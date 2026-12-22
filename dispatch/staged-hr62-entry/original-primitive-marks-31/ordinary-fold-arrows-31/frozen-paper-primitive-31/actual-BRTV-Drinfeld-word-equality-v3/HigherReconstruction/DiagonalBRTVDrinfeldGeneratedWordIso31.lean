import HigherReconstruction.DiagonalBRTVDrinfeldWordExt31

/-! Generator-by-generator comparison of two literal Drinfeld quotient
models on the same source and marked objects. The extensions are
mutually inverse only with actual homogeneous generation on both models. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalTower (Chain)
universe u v w
variable {k : Type u} [Field k] {X : Type w}
variable {L Q T : Table.{u,v,w} k X} {Acy : X → Prop}

def strictDrinfeldSameLabelComp31
    (F : StrictConeFunctor31 L Q (fun x : X => x))
    (G : StrictConeFunctor31 Q T (fun x : X => x)) :
    StrictConeFunctor31 L T (fun x : X => x) where
  map A B := (G.map A B).comp (F.map A B)
  unit A := (congrArg ((G.map A A).app 0) (F.unit A)).trans (G.unit A)
  comp {A B C p q n} e f g := by
    change (G.map A C).app n ((F.map A C).app n (L.m e f g)) =
      T.m e ((G.map B C).app p ((F.map B C).app p f)) ((G.map A B).app q ((F.map A B).app q g))
    rw [F.comp,G.comp]

def strictDrinfeldSameLabelId31 (L : Table.{u,v,w} k X) :
    StrictConeFunctor31 L L (fun x : X => x) where
  map A B := Chain.id (L.hom A B)
  unit _ := rfl
  comp _ _ _ := rfl

namespace ExactDrinfeldFreeModel31
variable (A B : ExactDrinfeldFreeModel31 L Acy)

def exactDrinfeldToMarked31 :
    ExactDrinfeldStrictExtension31 A.ingress B.ingress A.epsilon B.epsilon :=
  A.extend B.dg (fun x : X => x) B.ingress B.epsilon B.d_epsilon

theorem exactDrinfeldRoundTrip_onWordSpanned31 (hA : A.ActuallyWordSpanned31) :
    ∀ U V n (x : (A.dg.hom U V).X n),
      ((B.exactDrinfeldToMarked31 A).extension.map U V).app n
        (((A.exactDrinfeldToMarked31 B).extension.map U V).app n x) = x := by
  let f := A.exactDrinfeldToMarked31 B
  let g := B.exactDrinfeldToMarked31 A
  let fg := strictDrinfeldSameLabelComp31 f.extension g.extension
  let I := strictDrinfeldSameLabelId31 A.dg
  intro U V n x
  refine A.maps_agree_of_actualWordSpanned31 fg I hA ?_ ?_ U V n x
  · intro U V n x
    change (g.extension.map U V).app n ((f.extension.map U V).app n
      ((A.ingress.map U V).app n x)) = (A.ingress.map U V).app n x
    exact (congrArg ((g.extension.map U V).app n) (f.onSource U V n x)).trans
      (g.onSource U V n x)
  · intro U h
    change (g.extension.map U U).app (-1) ((f.extension.map U U).app (-1) (A.epsilon U h)) =
      A.epsilon U h
    exact (congrArg ((g.extension.map U U).app (-1)) (f.onEpsilon U h)).trans
      (g.onEpsilon U h)

structure StrictWordIso31 where
  forward : ExactDrinfeldStrictExtension31 A.ingress B.ingress A.epsilon B.epsilon
  backward : ExactDrinfeldStrictExtension31 B.ingress A.ingress B.epsilon A.epsilon
  left (U V : X) (n : ℤ) (x : (A.dg.hom U V).X n) :
    (backward.extension.map U V).app n ((forward.extension.map U V).app n x) = x
  right (U V : X) (n : ℤ) (x : (B.dg.hom U V).X n) :
    (forward.extension.map U V).app n ((backward.extension.map U V).app n x) = x

def exactDrinfeldSameWordIso31 (hA : A.ActuallyWordSpanned31) (hB : B.ActuallyWordSpanned31) :
    StrictWordIso31 A B where
  forward := A.exactDrinfeldToMarked31 B
  backward := B.exactDrinfeldToMarked31 A
  left := A.exactDrinfeldRoundTrip_onWordSpanned31 B hA
  right := B.exactDrinfeldRoundTrip_onWordSpanned31 A hB

def StrictWordIso31.forwardArrow31 (e : StrictWordIso31 A B) : A.dg.Arrow B.dg where
  f := e.forward.extension.map
  one := e.forward.extension.unit
  mul := e.forward.extension.comp
  quasi U V := DiagonalTriangle.bij_quasi (B.dg.hom U V) (e.forward.extension.map U V) (fun n => by
    let g : (B.dg.hom U V).X n →ₗ[k] (A.dg.hom U V).X n :=
      (e.backward.extension.map U V).app n
    constructor
    · intro x y h
      exact (e.left U V n x).symm.trans ((congrArg g h).trans (e.left U V n y))
    · intro y
      exact ⟨g y,e.right U V n y⟩)

#print axioms strictDrinfeldSameLabelComp31
#print axioms exactDrinfeldToMarked31
#print axioms exactDrinfeldRoundTrip_onWordSpanned31
#print axioms exactDrinfeldSameWordIso31
#print axioms StrictWordIso31.forwardArrow31
end ExactDrinfeldFreeModel31
end HigherReconstruction.PointRecovery.Morita.Table
end
