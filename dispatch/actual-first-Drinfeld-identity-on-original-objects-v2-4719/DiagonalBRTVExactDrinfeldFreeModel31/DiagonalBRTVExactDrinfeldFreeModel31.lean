import HigherReconstruction.DiagonalBRTVStrictMarkedConePush31

/-! Interface for the strict (free) dg quotient in Drinfeld,
"Dg quotients of dg categories", §3.1: same objects, adjoin a
degree −1 identity contraction at each object of the specified full
subcategory, and extend an actual strict dg functor with such
contractions, preserving these generators. This is a named external
construction interface, not a proof that an arbitrary dg table has
this property, nor a statement of any quasi-equivalence of targets. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w t
variable {k : Type u} [Field k] {X : Type w} {Y : Type t}
variable {L Q : Table.{u,v,w} k X} {M : Table.{u,v,t} k Y}
variable {Acy : X → Prop} {F : X → Y}

structure ExactDrinfeldStrictExtension31
    (j : StrictConeFunctor31 L Q (fun A : X => A)) (G : StrictConeFunctor31 L M F)
    (epsQ : ∀ A, Acy A → (Q.hom A A).X (-1))
    (epsM : ∀ A, Acy A → (M.hom (F A) (F A)).X (-1)) where
  extension : StrictConeFunctor31 Q M F
  onSource (A B : X) (n : ℤ) (x : (L.hom A B).X n) :
    (extension.map A B).app n ((j.map A B).app n x) = (G.map A B).app n x
  onEpsilon (A : X) (h : Acy A) : (extension.map A A).app (-1) (epsQ A h) = epsM A h

structure ExactDrinfeldFreeModel31 (L : Table.{u,v,w} k X) (Acy : X → Prop) where
  dg : Table.{u,v,w} k X
  ingress : StrictConeFunctor31 L dg (fun A : X => A)
  epsilon (A : X) (h : Acy A) : (dg.hom A A).X (-1)
  d_epsilon (A : X) (h : Acy A) : (dg.hom A A).d (-1) (epsilon A h) = dg.id A
  extend {Y : Type t} (M : Table.{u,v,t} k Y) (F : X → Y) (G : StrictConeFunctor31 L M F)
      (eps : ∀ A, Acy A → (M.hom (F A) (F A)).X (-1))
      (deps : ∀ A h, (M.hom (F A) (F A)).d (-1) (eps A h) = M.id (F A)) :
    ExactDrinfeldStrictExtension31 ingress G epsilon eps

#print axioms ExactDrinfeldStrictExtension31
#print axioms ExactDrinfeldFreeModel31
end HigherReconstruction.PointRecovery.Morita.Table
end
