import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawWordPure31

/-! Concrete carrier readbacks for a native literal Drinfeld quotient.
The equivalence is on each graded Hom carrier, not a supposed dg
equivalence. Its generator obligations are the actual length-zero row
and the one marked tensor step, with no hidden all-word equality. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31 L Acy)

def literalRawWordIn31 (A B : X) (q : ℤ) (n : ℕ) :
    (literalRawBlock31 L Acy n A B q).V →ₗ[k] literalRawWord31 L Acy A B q :=
  DirectSum.lof k ℕ (fun n => (literalRawBlock31 L Acy n A B q).V) n

def literalRawBlockPureIn31 (n : ℕ) (A B : X) (q : ℤ) (i : literalRawStepIdx31 Acy)
    (x : (L.hom i.1.val B).X (q+1-i.2)) (y : (literalRawBlock31 L Acy n A i.1.val i.2).V) :
    (literalRawBlock31 L Acy (n+1) A B q).V :=
  DirectSum.lof k (literalRawStepIdx31 Acy) (literalRawBlockCell31 L Acy n A B q) i (x ⊗ₜ[k] y)

structure ActualLiteralCarrierRead31 where
  carrier (A B : X) (q : ℤ) : literalRawWord31 L Acy A B q ≃ₗ[k] (Q.dg.hom A B).X q
  base (A B : X) (q : ℤ) (x : (L.hom A B).X q) :
    carrier A B q (literalRawWordIn31 (L:=L) (Acy:=Acy) A B q 0 x) =
      (Q.ingress.map A B).app q x
  step (n : ℕ) (A B : X) (q : ℤ) (i : literalRawStepIdx31 Acy)
      (x : (L.hom i.1.val B).X (q+1-i.2)) (y : (literalRawBlock31 L Acy n A i.1.val i.2).V) :
    carrier A B q (literalRawWordIn31 (L:=L) (Acy:=Acy) A B q (n+1)
      (literalRawBlockPureIn31 n A B q i x y)) =
      Q.dg.m (show (q+1-i.2)+(-1+i.2)=q by omega) ((Q.ingress.map i.1.val B).app (q+1-i.2) x)
        (Q.dg.m (show (-1:ℤ)+i.2=-1+i.2 from rfl) (Q.epsilon i.1.val i.1.property)
          (carrier A i.1.val i.2 (literalRawWordIn31 (L:=L) (Acy:=Acy) A i.1.val i.2 n y)))

#print axioms ActualLiteralCarrierRead31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
