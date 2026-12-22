import HigherReconstruction.HHBarCharPolyForm

/-!
Relative classes on a single object. Coefficientwise exactness alone
would not imply a well-defined specialization; we require ONE actual
pointwise-polynomial homotopy and specialize it on every input.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Prism
variable {D : RawDG k g}


structure PolyZ (D : RawDG k g) (p : ℤ) where
  z : ℕ → D.bar.cycles p
  finite : ∀ w, ∃ N, ∀ r ≥ N, read (z r).val w = 0

namespace PolyZ
variable (x y : PolyZ D p)

def same : Prop :=
  ∃ H : PolyForm k g (p-1), ∀ r, D.bar.diff (p-1) (H.co r).val = (x.z r).val - (y.z r).val

theorem same_coeff (e : x.same y) (r : ℕ) : D.bar.cls p (x.z r) = D.bar.cls p (y.z r) := by
  obtain ⟨H,e⟩ := e
  exact (D.bar.cls_eq _ _).mpr ⟨_,(H.co r).property,e r⟩

def co : PolyForm k g p := ⟨fun r => ⟨_,(x.z r).property.1⟩,x.finite⟩

theorem sum (t : k) (n : ℕ) :
    (x.co.partialValue t n).val = ∑ r ∈ Finset.range n,t^r • (x.z r).val := by
  change (forms k g p).subtype (∑ r ∈ Finset.range n,t^r • x.co.co r) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun r _ => map_smul (forms k g p).subtype _ _)

theorem chain (t : k) (n : ℕ) : D.bar.diff p (x.co.partialValue t n).val = 0 := by
  rw [sum,map_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [map_smul,show D.bar.diff p (x.z r).val = 0 from (x.z r).property.2,smul_zero]

def specialize (t : k) : D.bar.cycles p := by
  refine ⟨x.co.fiberMap t,x.co.fiber_form t,?_⟩
  change D.bar.diff p (x.co.fiberMap t) = 0
  apply LinearMap.ext
  intro v
  obtain ⟨M,hM⟩ := x.co.eventually_value t v
  obtain ⟨N,hN⟩ := x.co.eventually_value t (D.bar.b v)
  have e := LinearMap.congr_fun (x.chain t (max M N)) v
  rw [AlgebraBar.diff_eq,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,hM _ (le_max_left _ _),hN _ (le_max_right _ _)] at e
  exact e

theorem compare_partial (H : PolyForm k g (p-1)) (e : ∀ r,
    D.bar.diff (p-1) (H.co r).val = (x.z r).val - (y.z r).val) (t : k) (n : ℕ) :
    D.bar.diff (p-1) (H.partialValue t n).val =
      (x.co.partialValue t n).val - (y.co.partialValue t n).val := by
  change D.bar.diff (p-1) ((forms k g (p-1)).subtype
    (∑ r ∈ Finset.range n,t^r • H.co r)) = _
  rw [x.sum,y.sum,← Finset.sum_sub_distrib,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [map_smul,map_smul,Submodule.subtype_apply,e,smul_sub]

theorem same_specialize (e : x.same y) (t : k) :
    D.bar.cls p (x.specialize t) = D.bar.cls p (y.specialize t) := by
  obtain ⟨H,e⟩ := e
  refine (D.bar.cls_eq _ _).mpr ⟨H.fiberMap t,H.fiber_form t,?_⟩
  change D.bar.diff (p-1) (H.fiberMap t) = x.co.fiberMap t - y.co.fiberMap t
  apply LinearMap.ext
  intro v
  obtain ⟨M,hM⟩ := H.eventually_value t v
  obtain ⟨N,hN⟩ := H.eventually_value t (D.bar.b v)
  obtain ⟨J,hJ⟩ := x.co.eventually_value t v
  obtain ⟨K,hK⟩ := y.co.eventually_value t v
  let n := M+N+J+K
  have a := LinearMap.congr_fun (x.compare_partial y H e t n) v
  rw [AlgebraBar.diff_eq,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,LinearMap.sub_apply,hM n (by omega),hN n (by omega),
    hJ n (by omega),hK n (by omega)] at a
  exact a

#print axioms same_coeff
#print axioms specialize
#print axioms same_specialize
end PolyZ
end Prism
end HigherReconstruction.Characteristic.DiagonalBar
