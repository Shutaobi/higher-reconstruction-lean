import HigherReconstruction.HHSharpFinite
import HigherReconstruction.HHSharpCounterexample

/-!
# One critical word gives the same full cohomology bimodule

Over a degree-zero field, a one-dimensional layer has its ordinary
bimodule structure. We work with cycles and classes of the actual dg
algebra and identify the scalar by the coefficient of the unique word.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

open HigherReconstruction.HHSemi HigherReconstruction.HHPrimitive

namespace Grading

variable (D : Grading k Q R)

def cohomPiece (i : ℤ) : Cohom D.side i ≃ₗ[k] D.W i := by
  let E := cycles D.side i
  have j : Function.Injective (cls D.side i) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,_,e⟩ := (cls_zero _ x).mp hx
    exact Subtype.ext (e.symm.trans (LinearMap.congr_fun D.zero y))
  have h : E = D.W i := by
    rw [show E = D.side.weight i ⊓ LinearMap.ker D.side.dQ from rfl,D.zero,
      LinearMap.ker_zero,inf_top_eq,D.weight_eq]
  exact (LinearEquiv.ofBijective _ ⟨j,cls_surjective D.side i⟩).symm.trans
    (LinearEquiv.ofEq _ _ h)

end Grading

namespace TensorWords

variable (k I) (g : I → ℤ) (w : List I) (p : ℤ)

def sole (eq : degree g w = p) (only : ∀ v, degree g v = p → v = w) :
    Homogeneous k g p ≃ₗ[k] k := by
  classical
  let f := (coeff (k:=k) w).comp (Homogeneous k g p).subtype
  apply LinearEquiv.ofBijective f
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    apply Subtype.ext
    apply Finsupp.ext
    intro a
    by_contra ne
    have e : degree g (FreeMonoid.toList a) = p := (Finsupp.mem_supported k x.val).mp
      x.property (Finsupp.mem_support_iff.mpr ne)
    have aw : a = FreeMonoid.ofList w := congrArg FreeMonoid.ofList (only _ e)
    rw [aw] at ne
    exact ne h
  · intro c
    have hw : word w ∈ Homogeneous k g p := eq ▸ (word_grade g w (k:=k))
    refine ⟨⟨c • word w,Submodule.smul_mem _ _ hw⟩,?_⟩
    change coeff (k:=k) w (c • word w) = _
    rw [map_smul,coeff_word,if_pos rfl,smul_eq_mul,mul_one]

theorem all_scalars : Function.Surjective (algebraMap k (Env k k)) := by
  intro x
  have onto : Function.Surjective (rightIncl k k) :=
    Algebra.TensorProduct.includeRight_surjective kᵐᵒᵖ (show Function.Surjective (algebraMap k k) from Function.surjective_id)
  obtain ⟨b,rfl⟩ := onto x
  exact ⟨b.unop,((rightIncl k k).commutes b.unop).symm⟩

variable {k I}
variable {B T : Type u} [Ring T] [Algebra k T]
  {U : Model k A k} {N : Model k B k} {P : DGSide U Q} {P' : DGSide N T}

theorem bimodule (q : Presents P) (r : Presents P')
    (e : Cohom P p ≃ₗ[k] Cohom P' p) : SameLayer q r p := by
  letI := cohomModule q p
  letI := cohomModule r p
  letI := cohomTower q p
  letI := cohomTower r p
  let f : Cohom P p →ₗ[Env k k] Cohom P' p := {
    toFun := e
    map_add' := map_add _
    map_smul' := by
      intro c x
      obtain ⟨a,rfl⟩ := all_scalars k c
      rw [IsScalarTower.algebraMap_smul,RingHom.id_apply,IsScalarTower.algebraMap_smul,map_smul] }
  exact ⟨LinearEquiv.ofBijective f e.bijective⟩

end TensorWords

end HigherReconstruction.HHSharp
