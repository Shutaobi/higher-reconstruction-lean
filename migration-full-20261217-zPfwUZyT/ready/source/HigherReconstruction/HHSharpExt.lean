import HigherReconstruction.HHSharpEvaluation

/-!
# Simple Ext as a graded dual, with a k-linear comparison to normal bar Hom

The degree p here is the actual Ext degree. The internal LinearSystem
API indexes a slice by p−1.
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


def trivialSlice (X : LinearSystem k) (d : ∀ i, X.d i = 0) (p : ℤ) :
    X.H p ≃ₗ[k] X.V (p+1) := by
  let C := LinearMap.ker (X.d (p+1))
  let B := LinearMap.range (X.boundary p)
  have mb : Function.Bijective B.mkQ := by
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_, B.mkQ_surjective⟩
    intro x h
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨y,rfl⟩ := h
    apply Subtype.ext
    exact LinearMap.congr_fun (d p) y
  have mc : Function.Bijective C.subtype := by
    refine ⟨C.subtype_injective,fun x => ?_⟩
    exact ⟨⟨x,LinearMap.mem_ker.mpr (LinearMap.congr_fun (d (p+1)) x)⟩,rfl⟩
  exact (LinearEquiv.ofBijective _ mb).symm.trans (LinearEquiv.ofBijective _ mc)

def trivialH (X : LinearSystem k) (d : ∀ i, X.d i = 0) (p : ℤ) :
    X.H (p-1) ≃ₗ[k] X.V p := by
  exact (trivialSlice X d (p-1)).trans ((show ∀ i j, i=j → X.V i ≃ₗ[k] X.V j from fun i j e => by
    subst j;exact LinearEquiv.refl k _) (p-1+1) p (sub_add_cancel p 1))

namespace Cells
variable (C : Cells P I) (H : C.Exact)

abbrev Ext (p : ℤ) := NormalH P (scalar C.residue) (scalar C.residue) p

def extEquiv (H : C.Exact) (p : ℤ) : C.Ext p ≃ₗ[k] (C.Index p → k) :=
  (normalToResolved (C.resolution H) (scalar C.residue) p).trans
    ((trivialH _ (C.differential_zero H) p).trans (C.evaluation H p))

include H in
theorem vanish (p : ℤ) (z : ∀ j, C.w j ≠ -p) : Subsingleton (C.Ext p) := by
  refine ⟨fun x y => (C.extEquiv H p).injective ?_⟩
  funext j
  exact (z _ j.property).elim

include H in
theorem vanish_above (d : ℤ) (hd : 0 ≤ d) (bound : ∀ i, 1-d ≤ C.deg i)
    (p : ℤ) (hp : d < p) : Subsingleton (C.Ext p) := by
  apply C.vanish H
  rintro (_|i)
  · rw [w];omega
  · rw [w];have := bound i;omega

def extOne (H : C.Exact) (p : ℤ) (i : Option I) (e : C.w i = -p)
    (unique : ∀ j, C.w j = -p → j = i) : C.Ext p ≃ₗ[k] k := by
  let v : (C.Index p → k) →ₗ[k] k := LinearMap.proj ⟨i,e⟩
  have h : Function.Bijective v := by
    constructor
    · intro a b g
      funext j
      have : j = (⟨i,e⟩ : C.Index p) := Subtype.ext (unique j.val j.property)
      rw [this]
      exact g
    · exact fun y => ⟨fun _ => y,rfl⟩
  exact (C.extEquiv H p).trans (LinearEquiv.ofBijective _ h)

include H in
theorem rank_one (p : ℤ) (i : Option I) (e : C.w i = -p)
    (unique : ∀ j, C.w j = -p → j = i) : Module.finrank k (C.Ext p) = 1 :=
  (C.extOne H p i e unique).finrank_eq.trans (Module.finrank_self k)

end Cells

end HigherReconstruction.HHSharp
