import HigherReconstruction.DiagonalBRTVDrinfeldWordJetRawHeadLaws31

/-! The actual source action on the whole finite-support direct sum. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}

theorem jetRawWordLin_ext31 {A B : X} {q : ℤ} {V : Type (u+1)} [AddCommGroup V] [Module k V]
    {F G : literalRawWord31 L Acy A B q →ₗ[k] V}
    (h : ∀ n x, F (literalRawWordIn31 A B q n x) = G (literalRawWordIn31 A B q n x)) : F = G := by
  apply DirectSum.linearMap_ext (R:=k) (M:=fun n : ℕ => (literalRawBlock31 L Acy n A B q).V)
  intro n
  apply LinearMap.ext
  intro x
  exact h n x

def jetRawHeadWord31 {B C : X} {p q m : ℤ} (e : p+q=m) (A : X) (f : (L.hom B C).X p) :
    literalRawWord31 L Acy A B q →ₗ[k] literalRawWord31 L Acy A C m :=
  DirectSum.toModule k ℕ _
    (fun n => (literalRawWordIn31 A C m n).comp (jetRawHeadBlock31 e A f n))

theorem jetRawHeadWord_in31 {B C : X} {p q m : ℤ} (e : p+q=m) (A : X) (f : (L.hom B C).X p)
    (n : ℕ) (x : (literalRawBlock31 L Acy n A B q).V) :
    jetRawHeadWord31 e A f (literalRawWordIn31 A B q n x) =
      literalRawWordIn31 A C m n (jetRawHeadBlock31 e A f n x) := by
  rw [literalRawWordIn31,jetRawHeadWord31,DirectSum.toModule_lof]
  rfl

theorem jetRawHeadWord_add31 {B C : X} {p q m : ℤ} (e : p+q=m) (A : X) (f g : (L.hom B C).X p) :
    jetRawHeadWord31 (Acy:=Acy) e A (f+g) = jetRawHeadWord31 e A f + jetRawHeadWord31 e A g := by
  apply jetRawWordLin_ext31
  intro n x
  simp only [LinearMap.add_apply,jetRawHeadWord_in31,jetRawHeadBlock_add31,map_add]

theorem jetRawHeadWord_smul31 {B C : X} {p q m : ℤ} (e : p+q=m)
    (A : X) (a : k) (f : (L.hom B C).X p) :
    jetRawHeadWord31 (Acy:=Acy) e A (a • f) = a • jetRawHeadWord31 e A f := by
  apply jetRawWordLin_ext31
  intro n x
  simp only [LinearMap.smul_apply,jetRawHeadWord_in31,jetRawHeadBlock_smul31,map_smul]

theorem jetRawHeadWord_unit31 (A B : X) (q : ℤ) :
    jetRawHeadWord31 (Acy:=Acy) (zero_add q) A (L.id B) = LinearMap.id := by
  apply jetRawWordLin_ext31
  intro n x
  rw [jetRawHeadWord_in31,jetRawHeadBlock_unit31]
  rfl

theorem jetRawHeadWord_comp31 {B C D : X} {p q r n m s : ℤ}
    (e : p+q=n) (h : n+r=m) (j : q+r=s) (d : p+s=m)
    (A : X) (f : (L.hom C D).X p) (g : (L.hom B C).X q) :
    (jetRawHeadWord31 (Acy:=Acy) d A f).comp (jetRawHeadWord31 j A g) =
      jetRawHeadWord31 h A (L.m e f g) := by
  apply jetRawWordLin_ext31
  intro l x
  simp only [LinearMap.comp_apply,jetRawHeadWord_in31]
  exact congrArg (literalRawWordIn31 A D m l)
    (LinearMap.congr_fun (jetRawHeadBlock_comp31 e h j d A f g l) x)

#print axioms jetRawWordLin_ext31
#print axioms jetRawHeadWord31
#print axioms jetRawHeadWord_in31
#print axioms jetRawHeadWord_add31
#print axioms jetRawHeadWord_smul31
#print axioms jetRawHeadWord_unit31
#print axioms jetRawHeadWord_comp31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
