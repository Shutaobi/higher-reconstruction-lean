import HigherReconstruction.DiagonalBRTVDrinfeldWordJetRawWordAction31

/-! A marked epsilon prefixes the literal raw tensor with one new
unit head. Its readback recovers the exact original marked slot. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}

def jetRawUnitAt31 (L : Table.{u,u+1,u+1} k X) (B : X) {q : ℤ} (h : 0=q) :
    (L.hom B B).X q :=
  h ▸ L.id B

theorem jetRawComp_unitAt_right31 {B C : X} {p q : ℤ} (h : 0=q) (e : p+q=p)
    (f : (L.hom B C).X p) : L.m e f (jetRawUnitAt31 L B h) = f := by
  subst q
  exact (L.unit f).2

def jetRawEpsilonBlock31 (L : Table.{u,u+1,u+1} k X)
    (A B : X) {q m : ℤ} (e : -1+q=m) (hB : Acy B) (n : ℕ) :
    (literalRawBlock31 L Acy n A B q).V →ₗ[k] (literalRawBlock31 L Acy (n+1) A B m).V :=
  let i : literalRawStepIdx31 Acy := (⟨B,hB⟩,q)
  (DirectSum.lof k (literalRawStepIdx31 Acy) (literalRawBlockCell31 L Acy n A B m) i).comp
    (TensorProduct.mk k _ _ (jetRawUnitAt31 L B (show (0:ℤ)=m+1-i.2 by
      change (0:ℤ)=m+1-q
      omega)))

theorem jetRawEpsilonBlock_pure31 (A B : X) {q m : ℤ} (e : -1+q=m) (hB : Acy B)
    (n : ℕ) (x : (literalRawBlock31 L Acy n A B q).V) :
    jetRawEpsilonBlock31 L A B e hB n x =
      literalRawBlockPureIn31 n A B m (⟨B,hB⟩,q)
        (jetRawUnitAt31 L B (show (0:ℤ)=m+1-q by omega)) x := rfl

def jetRawEpsilonWord31 (L : Table.{u,u+1,u+1} k X)
    (A B : X) {q m : ℤ} (e : -1+q=m) (hB : Acy B) :
    literalRawWord31 L Acy A B q →ₗ[k] literalRawWord31 L Acy A B m :=
  DirectSum.toModule k ℕ _
    (fun n => (literalRawWordIn31 A B m (n+1)).comp (jetRawEpsilonBlock31 L A B e hB n))

theorem jetRawEpsilonWord_in31 (A B : X) {q m : ℤ} (e : -1+q=m) (hB : Acy B)
    (n : ℕ) (x : (literalRawBlock31 L Acy n A B q).V) :
    jetRawEpsilonWord31 L A B e hB (literalRawWordIn31 A B q n x) =
      literalRawWordIn31 A B m (n+1) (jetRawEpsilonBlock31 L A B e hB n x) := by
  rw [literalRawWordIn31,jetRawEpsilonWord31,DirectSum.toModule_lof]
  rfl

theorem jetRawHead_unitAtBase31 (A B : X) (q : ℤ) (x : (L.hom A B).X q) :
    jetRawHeadWord31 (Acy:=Acy) (add_zero q) A x (literalRawWordIn31 A A 0 0 (L.id A)) =
      literalRawWordIn31 A B q 0 x := by
  rw [jetRawHeadWord_in31]
  exact congrArg (literalRawWordIn31 A B q 0) (L.unit x).2

theorem jetRawHead_epsilon_pure31 (n : ℕ) (A C : X) (q : ℤ) (i : literalRawStepIdx31 Acy)
    (x : (L.hom i.1.val C).X (q+1-i.2)) (y : (literalRawBlock31 L Acy n A i.1.val i.2).V) :
    jetRawHeadWord31 (show (q+1-i.2)+(-1+i.2)=q by omega) A x
      (jetRawEpsilonWord31 L A i.1.val (show -1+i.2=-1+i.2 from rfl) i.1.property
        (literalRawWordIn31 A i.1.val i.2 n y)) =
      literalRawWordIn31 A C q (n+1) (literalRawBlockPureIn31 n A C q i x y) := by
  rcases i with ⟨⟨B,hB⟩,r⟩
  rw [jetRawEpsilonWord_in31,jetRawHeadWord_in31,jetRawEpsilonBlock_pure31,jetRawHeadBlock_pure31]
  apply congrArg (literalRawWordIn31 A C q (n+1))
  apply congrArg (fun head => literalRawBlockPureIn31 n A C q (⟨B,hB⟩,r) head y)
  exact jetRawComp_unitAt_right31 _ _ x

#print axioms jetRawUnitAt31
#print axioms jetRawComp_unitAt_right31
#print axioms jetRawEpsilonBlock31
#print axioms jetRawEpsilonBlock_pure31
#print axioms jetRawEpsilonWord31
#print axioms jetRawEpsilonWord_in31
#print axioms jetRawHead_unitAtBase31
#print axioms jetRawHead_epsilon_pure31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
