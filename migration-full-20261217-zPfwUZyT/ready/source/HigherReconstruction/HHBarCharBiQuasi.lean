import HigherReconstruction.HHBarCharBiModule

/-!
Chain-level augmentation and surjective quasi-isomorphism. The
augmentation kernel contracts by prepending the unit, over k only.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalRight DiagonalDGA DiagonalOrdinary
open scoped TensorProduct
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {p q n : ℤ}
  {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k}
set_option maxHeartbeats 640000

namespace Frame
variable (F : Frame D B)

def liftPiece (f : V k A →ₗ[k] L k A)
    (h : ∀ x ∈ piece k g p, Grade g (q-1) (f x)) :
    (bar D).X p →ₗ[k] B.c.X q where
  toFun v := (F.onto (h _ v.property)).choose
  map_add' v w := by
    apply F.injective q
    rw [(F.onto (h _ (v+w).property)).choose_spec,map_add,
      (F.onto (h _ v.property)).choose_spec,(F.onto (h _ w.property)).choose_spec]
    exact map_add f v.val w.val
  map_smul' r v := by
    apply F.injective q
    change F.encode q (F.onto (h _ (r • v).property)).choose =
      F.encode q (r • (F.onto (h _ v.property)).choose)
    rw [(F.onto (h _ (r • v).property)).choose_spec,map_smul,
      (F.onto (h _ v.property)).choose_spec]
    exact map_smul f r v.val

theorem lift_encode (f : V k A →ₗ[k] L k A)
    (h : ∀ x ∈ piece k g p, Grade g (q-1) (f x)) (x : (bar D).X p) :
    F.encode q (F.liftPiece f h x) = f x.val := (F.onto (h _ x.property)).choose_spec

def beta : DiagonalTower.Chain (bar D) B.c where
  app _ := F.liftPiece (aug D) (fun _ h => aug_grade D h)
  comm n x := by
    apply F.injective _
    rw [F.d,F.lift_encode,F.lift_encode]
    exact (aug_d D x.val).symm

theorem beta_val (x : (bar D).X p) : F.encode p (F.beta.app p x) = aug D x.val :=
  F.lift_encode (aug D) (fun _ h => aug_grade D h) x

def sectionAt (x : B.c.X p) : (bar D).X p :=
  ⟨_,section_mem D F.unit (F.grade x)⟩

theorem beta_section (x : B.c.X p) : F.beta.app p (F.sectionAt x) = x := by
  apply F.injective p
  rw [F.beta_val]
  exact F.unit.section_aug _

theorem section_closed (x : B.c.X p) (h : B.c.d p x = 0) :
    (bar D).d p (F.sectionAt x) = 0 := by
  apply Subtype.ext
  change bd D (F.unit.sectionMap (F.encode p x)) = 0
  rw [F.unit.section_d,← F.d,h,map_zero,map_zero]

theorem beta_cover : Cover F.beta := by
  constructor
  · intro n y
    exact ⟨F.sectionAt y,F.beta_section y⟩
  · intro n x hx ha
    have ex : bd D x.val = 0 := congrArg Subtype.val hx
    have ea : aug D x.val = 0 := by rw [← F.beta_val,ha,map_zero]
    have h := contracting D F.unit x.property
    rw [add_sub_cancel_right] at h
    let y : (bar D).X n := ⟨_,h⟩
    refine ⟨y,Subtype.ext ?_,?_⟩
    · have e := F.unit.contract x.property.1
      rw [ex,mul_zero,add_zero,ea,map_zero,sub_zero] at e
      exact e
    · apply F.injective n
      rw [F.beta_val,map_zero,aug,LinearMap.neg_apply,LinearMap.comp_apply,
        D.project_long, map_zero,neg_zero]
      exact atLeast_mul (atLeast_letter _) x.property.1

theorem beta_quasi : Quasi F.beta := F.beta_cover.quasi

#print axioms beta_quasi
#print axioms section_closed
end Frame
end HigherReconstruction.Characteristic.DiagonalBar
