import HigherReconstruction.DiagonalBRTVDrinfeldWordGenerated31

/-! Strict maps agree on all original homogeneous arrow words
once they agree on the actual ingress and the actual marked epsilon. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
universe u v w t
variable {k : Type u} [Field k] {X : Type w} {Y : Type t}
variable {L : Table.{u,v,w} k X} {Acy : X → Prop} {M : Table.{u,v,t} k Y}
variable (Q : ExactDrinfeldFreeModel31 L Acy)
variable {F : X → Y} (U V : StrictConeFunctor31 Q.dg M F)

theorem maps_agree_onActualWord31
    (hs : ∀ A B n (x : (L.hom A B).X n),
      (U.map A B).app n ((Q.ingress.map A B).app n x) =
        (V.map A B).app n ((Q.ingress.map A B).app n x))
    (he : ∀ A (h : Acy A), (U.map A A).app (-1) (Q.epsilon A h) =
      (V.map A A).app (-1) (Q.epsilon A h))
    {A B : X} {n : ℤ} {x : (Q.dg.hom A B).X n} (hx : Q.ActualWordGenerated31 n x) :
    (U.map A B).app n x = (V.map A B).app n x := by
  induction hx with
  | source A B n x => exact hs A B n x
  | epsilon A h => exact he A h
  | zero A B n => rw [map_zero,map_zero]
  | add _ _ i j => rw [map_add,map_add,i,j]
  | smul c _ i => rw [map_smul,map_smul,i]
  | comp e _ _ i j => rw [U.comp,V.comp,i,j]

theorem maps_agree_of_actualWordSpanned31
    (hw : Q.ActuallyWordSpanned31)
    (hs : ∀ A B n (x : (L.hom A B).X n),
      (U.map A B).app n ((Q.ingress.map A B).app n x) =
        (V.map A B).app n ((Q.ingress.map A B).app n x))
    (he : ∀ A (h : Acy A), (U.map A A).app (-1) (Q.epsilon A h) =
      (V.map A A).app (-1) (Q.epsilon A h))
    (A B : X) (n : ℤ) (x : (Q.dg.hom A B).X n) :
    (U.map A B).app n x = (V.map A B).app n x :=
  maps_agree_onActualWord31 Q U V hs he (hw A B n x)

#print axioms maps_agree_onActualWord31
#print axioms maps_agree_of_actualWordSpanned31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
