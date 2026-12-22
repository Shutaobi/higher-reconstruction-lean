import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawSourceAttach31
import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawEpsilonAttach31

/-! Generator prefix maps preserve the actual evaluated finite-length
range. Reduction is through the true outer DirectSum, including arbitrary
tensors in each constituent block. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Acy)

theorem literalRawWord_range_maps31 {A B : X} {q : ℤ}
    {V : Type (u+1)} [AddCommGroup V] [Module k V]
    (f : (Q.dg.hom A B).X q →ₗ[k] V) (P : Submodule k V)
    (hb : ∀ n x, f (Q.literalRawBlockEval31 n A B q x) ∈ P)
    {y : (Q.dg.hom A B).X q} (hy : y ∈ (LinearMap.range (Q.literalRawWordEval31 A B q))) :
    f y ∈ P := by
  classical
  obtain ⟨x,rfl⟩ := hy
  let F := f.comp (Q.literalRawWordEval31 A B q)
  change F x ∈ P
  have hz : F 0 ∈ P := by rw [map_zero]; exact P.zero_mem
  have ha : ∀ a b, F a ∈ P → F b ∈ P → F (a+b) ∈ P := by
    intro a b ha hb
    rw [map_add]
    exact P.add_mem ha hb
  refine DirectSum.induction_on x hz ?_ ha
  intro n z
  change f (Q.literalRawWordEval31 A B q (literalRawWordIn31 A B q n z)) ∈ P
  rw [Q.literalRawWordEval_in31]
  exact hb n z

theorem literalRawSource_mul_range31 {A B C : X} {p q m : ℤ}
    (e : p+q=m) (f : (L.hom B C).X p) {y : (Q.dg.hom A B).X q}
    (hy : y ∈ (LinearMap.range (Q.literalRawWordEval31 A B q))) :
    Q.dg.m e ((Q.ingress.map B C).app p f) y ∈ (LinearMap.range (Q.literalRawWordEval31 A C m)) :=
  Q.literalRawWord_range_maps31 (Q.dg.m e ((Q.ingress.map B C).app p f)) _
    (fun n z => Q.literalRawSource_mul_block_mem31 n e f z) hy

theorem literalRawEpsilon_mul_range31 {A B : X} {q m : ℤ}
    (e : -1+q=m) (hB : Acy B) {y : (Q.dg.hom A B).X q}
    (hy : y ∈ (LinearMap.range (Q.literalRawWordEval31 A B q))) :
    Q.dg.m e (Q.epsilon B hB) y ∈ (LinearMap.range (Q.literalRawWordEval31 A B m)) :=
  Q.literalRawWord_range_maps31 (Q.dg.m e (Q.epsilon B hB)) _
    (fun n z => Q.literalRawEpsilon_mul_block_mem31 n e hB z) hy

#print axioms literalRawWord_range_maps31
#print axioms literalRawSource_mul_range31
#print axioms literalRawEpsilon_mul_range31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
