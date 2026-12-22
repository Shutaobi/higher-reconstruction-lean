import HigherReconstruction.DiagonalBRTVDrinfeldWordJetRawWordAction31
import HigherReconstruction.DiagonalBRTVDrinfeldWordJetLinear31

/-! Literal raw words out of the fixed original label A, acted on strictly
by the graded source table before any dg extension is invoked. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
open DrinfeldWordJet31

def jetRawFibres31 (L : Table.{u,u+1,u+1} k X) (Acy : X → Prop) (A B : X) (q : ℤ) :
    LiteralWordLinear31 k :=
  literalWordLinearOf31 (literalRawWord31 L Acy A B q)

def jetRawSourceLin31 (A B C : X) (p : ℤ) :
    (L.hom B C).X p →ₗ[k]
      JetGraded31 (jetRawFibres31 L Acy A B) (jetRawFibres31 L Acy A C) p where
  toFun f := fun q m e => jetRawHeadWord31 e.down A f
  map_add' f g := by
    apply jetGraded_ext31
    intro q m e x
    exact LinearMap.congr_fun (jetRawHeadWord_add31 e A f g) x
  map_smul' a f := by
    apply jetGraded_ext31
    intro q m e x
    exact LinearMap.congr_fun (jetRawHeadWord_smul31 e A a f) x

theorem jetRawSourceLin_unit31 (A B : X) :
    jetRawSourceLin31 (Acy:=Acy) A B B 0 (L.id B) = jetGradId31 (jetRawFibres31 L Acy A B) := by
  apply jetGraded_ext31
  intro q m e x
  obtain rfl : m=q := by omega
  exact LinearMap.congr_fun (jetRawHeadWord_unit31 (L:=L) (Acy:=Acy) A B q) x

theorem jetRawSourceLin_comp31 (A : X) {B C D : X} {p q n : ℤ} (e : p+q=n)
    (f : (L.hom C D).X p) (g : (L.hom B C).X q) :
    jetRawSourceLin31 (Acy:=Acy) A B D n (L.m e f g) =
      jetGradComp31 e (jetRawSourceLin31 A C D p f) (jetRawSourceLin31 A B C q g) := by
  apply jetGraded_ext31
  intro r m h x
  rw [jetGradComp_at31 e _ _ h rfl]
  exact (LinearMap.congr_fun (jetRawHeadWord_comp31 e h rfl (show p+(q+r)=m by omega)
    A f g) x).symm

#print axioms jetRawFibres31
#print axioms jetRawSourceLin31
#print axioms jetRawSourceLin_unit31
#print axioms jetRawSourceLin_comp31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
