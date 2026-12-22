import HigherReconstruction.DiagonalBRTVDrinfeldWordJetRawGradedSource31
import HigherReconstruction.DiagonalBRTVDrinfeldWordJetTable31

/-! The original source map into the separating dg target is a strict
homogeneous map f↦(F(f),F(df)). This is not a replacement of the
given free model or of the specified contractions. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
open DrinfeldWordJet31
open DiagonalTower (Chain)
open DiagonalWeights (twist)

def jetRawSourceJet31 (A B C : X) (p : ℤ) :
    (L.hom B C).X p →ₗ[k] JetHom31 (jetRawFibres31 L Acy A B) (jetRawFibres31 L Acy A C) p :=
  (jetRawSourceLin31 A B C p).prod ((jetRawSourceLin31 A B C (p+1)).comp ((L.hom B C).d p))

def jetRawSourceChain31 (A B C : X) :
    Chain (L.hom B C) (jetHomComplex31 (jetRawFibres31 L Acy A B) (jetRawFibres31 L Acy A C)) where
  app := jetRawSourceJet31 A B C
  comm p x := by
    apply Prod.ext
    · rfl
    · change (0 : JetGraded31 (jetRawFibres31 L Acy A B) (jetRawFibres31 L Acy A C) (p+1+1)) =
        jetRawSourceLin31 A B C (p+1+1) ((L.hom B C).d (p+1) ((L.hom B C).d p x))
      rw [(L.hom B C).dd,map_zero]

def jetRawSourceFunctor31 (A : X) :
    StrictConeFunctor31 L (jetTargetTable31 (jetRawFibres31 L Acy A)) (fun B : X => B) where
  map B C := jetRawSourceChain31 A B C
  unit B := by
    apply Prod.ext
    · exact jetRawSourceLin_unit31 (L:=L) (Acy:=Acy) A B
    · change jetRawSourceLin31 (Acy:=Acy) A B B (0+1) ((L.hom B B).d 0 (L.id B)) = 0
      rw [L.closed B,map_zero]
  comp {B C D p q n} e f g := by
    apply Prod.ext
    · exact jetRawSourceLin_comp31 (Acy:=Acy) A e f g
    · change jetRawSourceLin31 (Acy:=Acy) A B D (n+1) ((L.hom B D).d n (L.m e f g)) =
        jetGradComp31 (show p+1+q=n+1 by omega)
          (jetRawSourceLin31 A C D (p+1) ((L.hom C D).d p f)) (jetRawSourceLin31 A B C q g) +
        twist p (jetGradComp31 (show p+(q+1)=n+1 by omega)
          (jetRawSourceLin31 A C D p f) (jetRawSourceLin31 A B C (q+1) ((L.hom B C).d q g)))
      rw [L.leibniz e,map_add,DiagonalWeights.twist_map,jetRawSourceLin_comp31,jetRawSourceLin_comp31]

theorem jetRawSourceFunctor_first31 (A B C : X) {p q m : ℤ} (e : p+q=m)
    (f : (L.hom B C).X p) (x : literalRawWord31 L Acy A B q) :
    (((jetRawSourceFunctor31 (L:=L) (Acy:=Acy) A).map B C).app p f).1 q m ⟨e⟩ x =
      jetRawHeadWord31 e A f x := rfl

#print axioms jetRawSourceJet31
#print axioms jetRawSourceChain31
#print axioms jetRawSourceFunctor31
#print axioms jetRawSourceFunctor_first31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
