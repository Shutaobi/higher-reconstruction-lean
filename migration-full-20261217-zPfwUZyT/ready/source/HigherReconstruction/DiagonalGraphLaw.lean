import HigherReconstruction.DiagonalGraphMixed
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


/- Keller, §4.5. Objects on the left belong to A, objects on the
right to B. For F : A → B the only off-diagonal arrows are b ⟶ a
with entries B(b, F a); no inversion or opposite-category ambiguity. -/
namespace Graph
open Sum
variable (F : L.Embedding M)


theorem void_zero {s : S} {t : T} (x : (edge F (.inl s) (.inr t)).X i) : x = 0 := rfl

theorem map_mul (e : i+j=n) (x : (L.hom V W).X i) (y : (L.hom U V).X j) :
    (F.arrow.f U W).app n (L.m e x y) =
      M.m e ((F.arrow.f V W).app i x) ((F.arrow.f U V).app j y) :=
  F.arrow.mul _ _ _

theorem assoc {A B C D : S ⊕ T} (e : i+j=n) (h : n+q=t)
    (x : (edge F C D).X i) (y : (edge F B C).X j) (z : (edge F A B).X q) :
    times F h (times F e x y) z =
      times F (show i+(j+q)=t by omega) x (times F rfl y z) := by
  cases A <;> cases B <;> cases C <;> cases D
  all_goals first
    | exact L.assoc e h _ _ _
    | exact M.assoc e h _ _ _
    | rfl
    | (have hx := void_zero F x; rw [hx]; simp only [map_zero,LinearMap.zero_apply])
    | (have hy := void_zero F y; rw [hy]; simp only [map_zero,LinearMap.zero_apply])
    | (have hz := void_zero F z; rw [hz]; simp only [map_zero])
    | skip
  all_goals simp only [edge,times,LinearMap.comp_apply]
  all_goals erw [map_mul]; exact M.assoc e h _ _ _

theorem map_d (x : (L.hom U V).X i) :
    (F.arrow.f U V).app (i+1) ((L.hom U V).d i x) =
      (M.hom (F.obj U) (F.obj V)).d i ((F.arrow.f U V).app i x) :=
  ((F.arrow.f U V).comm i x).symm

theorem differential {A B C : S ⊕ T} (e : i+j=n)
    (x : (edge F B C).X i) (y : (edge F A B).X j) :
    (edge F A C).d n (times F e x y) =
      times F (show i+1+j=n+1 by omega) ((edge F B C).d i x) y +
      twist i (times F (show i+(j+1)=n+1 by omega) x ((edge F A B).d j y)) := by
  cases A <;> cases B <;> cases C
  all_goals first
    | exact L.leibniz e _ _
    | exact M.leibniz e _ _
    | rfl
    | (have hx := void_zero F x; rw [hx]; simp only [map_zero,LinearMap.zero_apply,twist_zero,zero_add])
    | (have hy := void_zero F y; rw [hy]; simp only [map_zero,twist_zero,zero_add])
    | skip
  all_goals simp only [edge,times,LinearMap.comp_apply]
  all_goals erw [map_d]; exact M.leibniz e _ _

#print axioms assoc
#print axioms differential
end Graph
end Table
end HigherReconstruction.PointRecovery.Morita
end
