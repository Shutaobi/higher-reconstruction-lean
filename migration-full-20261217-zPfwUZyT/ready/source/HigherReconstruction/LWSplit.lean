import HigherReconstruction.LKObject
import HigherReconstruction.DiagonalKunnethProjection

/-! Marked contraction on the original chosen collection only. In each
homogeneous Hom, extend the actual projection to cohomology and select
the section so that a marked identity is lifted to itself. No assumption
of finite dimensionality of the raw Hom or of a splitting as algebras. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5700
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

variable (i j : Slot.{0})
local notation "U" => Ch S i j

theorem section_at (n : ℤ) :
    ∃ s : S.space i j n →ₗ[k] cycles (U) n,
      (∀ v, DiagonalClasses.cls (U) n (s v) = v) ∧
      ∀ v, i = j → n = 0 → HEq v (D.dg.ident (S.labels.obj i)) →
        HEq (s v).val (D.dg.id (S.labels.obj i)) := by
  obtain ⟨s,hs⟩ := (DiagonalClasses.cls (U) n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (exacts (U) n).mkQ_surjective)
  have q (x : S.space i j n) : DiagonalClasses.cls (U) n (s x) = x :=
    LinearMap.congr_fun hs _
  by_cases m : i = j ∧ n = 0
  · obtain ⟨eij,en0⟩ := m
    subst j
    subst n
    let e := D.dg.ident (S.labels.obj i)
    let z : cycles (Ch S i i) 0 := ⟨D.dg.id _,D.dg.closed _⟩
    have en : e ≠ 0 := S.alive i.1 i.2.down
    obtain ⟨ell,_,at_e⟩ := LinearMap.exists_extend_of_notMem
      (0 : (⊥ : Submodule k (S.space i i 0)) →ₗ[k] k)
      (by simpa using en : e ∉ (⊥ : Submodule k (S.space i i 0))) 1
    refine ⟨s + ell.smulRight (z - s e),?_,?_⟩
    · intro v
      rw [LinearMap.add_apply,LinearMap.smulRight_apply,map_add,map_smul,map_sub,q,q,
        show DiagonalClasses.cls (Ch S i i) 0 z = e from rfl,sub_self,smul_zero,add_zero]
    · intro v _ _ h
      have he : v = e := eq_of_heq h
      rw [he,LinearMap.add_apply,LinearMap.smulRight_apply,at_e,one_smul,add_sub_cancel]
  · exact ⟨s,q,fun _ x y _ => False.elim (m ⟨x,y⟩)⟩

theorem projection_at (n : ℤ) :
    ∃ p : (U).X n →ₗ[k] S.space i j n,
      ∀ z : cycles (U) n, p z.val = DiagonalClasses.cls (U) n z := by
  obtain ⟨p,hp⟩ := (DiagonalClasses.cls (U) n).exists_extend
  exact ⟨p,LinearMap.congr_fun hp⟩

def lift (n : ℤ) : S.space i j n →ₗ[k] (U).X n :=
  (cycles (U) n).subtype.comp (section_at S i j n).choose
def project (n : ℤ) : (U).X n →ₗ[k] S.space i j n :=
  (projection_at S i j n).choose

theorem lift_id (r : Slot.{0}) :
    lift S r r 0 (D.dg.ident (S.labels.obj r)) = D.dg.id (S.labels.obj r) :=
  eq_of_heq ((section_at S r r 0).choose_spec.2 _ rfl rfl HEq.rfl)

theorem lift_cycle (n : ℤ) (x : S.space i j n) :
    (U).d n (lift S i j n x) = 0 := ((section_at S i j n).choose x).property

theorem project_cycle (n : ℤ) (z : cycles (U) n) :
    project S i j n z.val = DiagonalClasses.cls (U) n z :=
  (projection_at S i j n).choose_spec z

theorem project_d (n : ℤ) (x : (U).X n) :
    project S i j (n+1) ((U).d n x) = 0 := by
  let z : cycles (U) (n+1) := ⟨(U).d n x,(U).dd n x⟩
  exact (project_cycle S i j _ z).trans
    ((Submodule.Quotient.mk_eq_zero (exacts (U) (n+1))).mpr ((boundary_at _).mpr ⟨x,rfl⟩))

theorem project_lift (n : ℤ) (x : S.space i j n) :
    project S i j n (lift S i j n x) = x :=
  (project_cycle S i j n ((section_at S i j n).choose x)).trans
    ((section_at S i j n).choose_spec.1 _)

#print axioms section_at
#print axioms lift_id
#print axioms project_d
#print axioms project_lift
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
