import HigherReconstruction.DiagonalBRTVDrinfeldWordJetRawExtension31

/-! First-coordinate action of the actual extension. It composes as an
ordinary graded action and reads the exact source and epsilon prefixes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
open DrinfeldWordJet31
variable (Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Acy)

def jetRawAct31 (A : X) {B C : X} {p q m : ℤ} (e : p+q=m)
    (f : (Q.dg.hom B C).X p) (x : literalRawWord31 L Acy A B q) :
    literalRawWord31 L Acy A C m :=
  (((Q.jetRawExtension31 A).extension.map B C).app p f).1 q m ⟨e⟩ x

theorem jetRawAct_source31 (A : X) {B C : X} {p q m : ℤ} (e : p+q=m)
    (f : (L.hom B C).X p) (x : literalRawWord31 L Acy A B q) :
    Q.jetRawAct31 A e ((Q.ingress.map B C).app p f) x = jetRawHeadWord31 e A f x :=
  congrArg (fun j : JetHom31 (jetRawFibres31 L Acy A B) (jetRawFibres31 L Acy A C) p =>
    j.1 q m ⟨e⟩ x) ((Q.jetRawExtension31 A).onSource B C p f)

theorem jetRawAct_epsilon31 (A B : X) {q m : ℤ} (e : -1+q=m) (h : Acy B)
    (x : literalRawWord31 L Acy A B q) :
    Q.jetRawAct31 A e (Q.epsilon B h) x = jetRawEpsilonWord31 L A B e h x :=
  congrArg (fun j : JetHom31 (jetRawFibres31 L Acy A B) (jetRawFibres31 L Acy A B) (-1) =>
    j.1 q m ⟨e⟩ x) ((Q.jetRawExtension31 A).onEpsilon B h)

theorem jetRawAct_comp31 (A : X) {B C D : X} {p q r n m s : ℤ}
    (e : p+q=n) (h : n+r=m) (j : q+r=s) (d : p+s=m)
    (f : (Q.dg.hom C D).X p) (g : (Q.dg.hom B C).X q) (x : literalRawWord31 L Acy A B r) :
    Q.jetRawAct31 A h (Q.dg.m e f g) x = Q.jetRawAct31 A d f (Q.jetRawAct31 A j g x) := by
  unfold jetRawAct31
  have he := (Q.jetRawExtension31 A).extension.comp e f g
  exact (congrArg (fun z : JetHom31 (jetRawFibres31 L Acy A B) (jetRawFibres31 L Acy A D) n =>
    z.1 r m ⟨h⟩ x) he).trans
      (jetGradComp_at31 e (((Q.jetRawExtension31 A).extension.map C D).app p f).1
        (((Q.jetRawExtension31 A).extension.map B C).app q g).1 h j x)

def jetRawDecoder31 (A B : X) (q : ℤ) :
    (Q.dg.hom A B).X q →ₗ[k] literalRawWord31 L Acy A B q where
  toFun f := Q.jetRawAct31 A (add_zero q) f (literalRawWordIn31 A A 0 0 (L.id A))
  map_add' f g := by
    unfold jetRawAct31
    rw [map_add]
    rfl
  map_smul' c f := by
    unfold jetRawAct31
    rw [map_smul]
    rfl

theorem jetRawDecoder_apply31 (A B : X) (q : ℤ) (f : (Q.dg.hom A B).X q) :
    Q.jetRawDecoder31 A B q f = Q.jetRawAct31 A (add_zero q) f (literalRawWordIn31 A A 0 0 (L.id A)) := rfl

#print axioms jetRawAct31
#print axioms jetRawAct_source31
#print axioms jetRawAct_epsilon31
#print axioms jetRawAct_comp31
#print axioms jetRawDecoder31
#print axioms jetRawDecoder_apply31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
