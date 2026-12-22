import HigherReconstruction.DiagonalWalkDegreeProfile
import Mathlib.LinearAlgebra.PiTensorProduct

/-! # The literal walk cochain on the actual homogeneous tensor factors

The values on input pure tensors are the original walk coefficients.
The full tensor family determines the original cochain, with no finite
support restriction on the set of profiles. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.DegreeProfile

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y : S} {n : ℕ} {r : ℤ}

set_option maxHeartbeats 560000

def coefficient (f : TermsAt L r) (s : DegreeProfile S x y n) (a : Input L s) :
    (Table.hom L x y).X (weight s+r) :=
  f (eval L s a) (congrArg (·+r) (eval_weight L s a))

theorem coefficient_update_linear (f : TermsAt L r) (hf : Multilinear f)
    (s : DegreeProfile S x y n) (a : Input L s) (i : Fin n) :
    ∃ t : (factor L s i : Type v) →ₗ[k] (Table.hom L x y).X (weight s+r),
      ∀ b, coefficient f s (Function.update a i b) = t b := by
  obtain ⟨b,c,p,v₀,u₀,e,he⟩ := update_is_slot L s a i
  have hd : v₀.deg+(p-1+u₀.deg) = weight s := by
    have h₀ := congrArg Walk.deg (he (0 : (factor L s i : Type v)))
    simpa only [eval_weight, deg_append, deg_cons] using h₀.symm
  let h : v₀.deg+(p-1+u₀.deg)+r = weight s+r := congrArg (·+r) hd
  obtain ⟨t,ht⟩ := hf v₀ u₀ h
  refine ⟨t.comp e.toLinearMap,fun d => ?_⟩
  have h₁ : coefficient f s (Function.update a i d) = Slot f v₀ u₀ h (e d) := by
    unfold coefficient Slot
    exact term_congr f (he d)
  exact h₁.trans (ht _)

def multilinearCoefficient (f : TermsAt L r) (hf : Multilinear f)
    (s : DegreeProfile S x y n) :
    MultilinearMap k (fun i => (factor L s i : Type v)) ((Table.hom L x y).X (weight s+r)) :=
  MultilinearMap.mk' (coefficient f s)
    (fun a i d e => by
      obtain ⟨t,ht⟩ := coefficient_update_linear f hf s a i
      simp only [ht, map_add])
    (fun a i c d => by
      obtain ⟨t,ht⟩ := coefficient_update_linear f hf s a i
      simp only [ht, map_smul])

abbrev InputTensor (L : Table.{u,v,w} k S) (s : DegreeProfile S x y n) :=
  PiTensorProduct k (fun i => (factor L s i : Type v))

def tensorCoefficient (f : TermsAt L r) (hf : Multilinear f) (s : DegreeProfile S x y n) :
    InputTensor L s →ₗ[k] (Table.hom L x y).X (weight s+r) :=
  PiTensorProduct.lift (multilinearCoefficient f hf s)

theorem tensorCoefficient_tprod (f : TermsAt L r) (hf : Multilinear f)
    (s : DegreeProfile S x y n) (a : Input L s) :
    tensorCoefficient f hf s (PiTensorProduct.tprod k a) = coefficient f s a :=
  PiTensorProduct.lift.tprod a

/-- The coefficient on the actual pure words uniquely specifies the
linear arrow out of each homogeneous tensor factor. -/
theorem tensorCoefficient_unique (f : TermsAt L r) (hf : Multilinear f)
    (s : DegreeProfile S x y n) (T : InputTensor L s →ₗ[k] (Table.hom L x y).X (weight s+r))
    (h : ∀ a, T (PiTensorProduct.tprod k a) = coefficient f s a) :
    T = tensorCoefficient f hf s := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro a
  exact (h a).trans (tensorCoefficient_tprod f hf s a).symm

/-- The complete tensor family detects equality on all actual words. -/
theorem tensorCoefficient_family_ext {f g : TermsAt L r} (hf : Multilinear f) (hg : Multilinear g)
    (h : ∀ (x y : S) (n : ℕ) (s : DegreeProfile S x y n),
      tensorCoefficient f hf s = tensorCoefficient g hg s) : @f = @g := by
  funext x y d v₀ e
  obtain ⟨n,s,a,ha⟩ := covers L v₀
  subst v₀
  have he : weight s+r = d := (congrArg (·+r) (eval_weight L s a)).symm.trans e
  cases he
  have H := LinearMap.congr_fun (h x y n s) (PiTensorProduct.tprod k a)
  rw [tensorCoefficient_tprod, tensorCoefficient_tprod] at H
  exact H

#print axioms coefficient_update_linear
#print axioms tensorCoefficient_tprod
#print axioms tensorCoefficient_unique
#print axioms tensorCoefficient_family_ext
end HigherReconstruction.PointRecovery.Morita.Table.Walk.DegreeProfile
end
