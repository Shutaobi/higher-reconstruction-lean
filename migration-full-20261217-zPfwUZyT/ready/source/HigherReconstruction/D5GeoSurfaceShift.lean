import HigherReconstruction.D5GeoMOVRelabel
import HigherReconstruction.D5GeoOddShift

/-!
No choice of the shift fixing the presented idempotent, even up to
conjugacy, needs to be provided. An arbitrary global odd unit in the
special fibre suffices once automorphisms are known to relabel the
primitive idempotents up to inner automorphism.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

namespace Fold

def relabel (X : Fold K R W) (α : R ≃ₐ[K] R) : Fold K R W where
  i := X.i.comp α.toAlgHom
  inj := X.inj.comp α.injective
  B := X.B
  split z := by
    obtain ⟨a,b,h,e⟩ := X.split z
    exact ⟨α.symm a,b,h,by simp [e]⟩
  disjoint a h := α.injective (by rw [map_zero]; exact X.disjoint (α a) h)
  left a _ h := X.left (α a) h
  right h a := X.right h (α a)
  pair h g := by
    obtain ⟨a,ha⟩ := X.pair h g
    exact ⟨α.symm a,by simp [ha]⟩

theorem adjust (X : Fold K R W) (e : R) (h : Wˣ) (odd : h.val ∈ X.B)
    (conj : ∀ α : R ≃ₐ[K] R, ∃ u : Rˣ, α e = u.val*e*(u⁻¹:Rˣ).val) :
    ∃ k : Wˣ, k.val ∈ X.B ∧ X.i e*k.val=k.val*X.i e := by
  obtain ⟨α,H⟩ := X.shift h odd
  obtain ⟨u,hu⟩ := conj α
  let k := Units.map X.i.toMonoidHom u⁻¹ * h
  have move : e*(u⁻¹:Rˣ).val=(u⁻¹:Rˣ).val*α e := by
    rw [hu,← mul_assoc,← mul_assoc,Units.inv_mul,one_mul]
  refine ⟨k,X.left _ odd,?_⟩
  change X.i e * (X.i (u⁻¹:Rˣ).val * h.val) = X.i (u⁻¹:Rˣ).val * h.val * X.i e
  rw [← mul_assoc,← map_mul,move,map_mul,mul_assoc,H,mul_assoc]

def specialUnit (X : Fold K R W) (e : R) (idem : e*e=e) (h : Wˣ)
    (odd : h.val ∈ X.B) (comm : X.i e*h.val=h.val*X.i e) :
    OddUnit X e (X.i e*h.val) := by
  have ie : X.i e * X.i e = X.i e := by rw [← map_mul,idem]
  have ci : X.i e * (h⁻¹:Wˣ).val = (h⁻¹:Wˣ).val * X.i e := by
    calc
      _ = (h⁻¹:Wˣ).val*(h.val*X.i e)*(h⁻¹:Wˣ).val := by
        rw [← mul_assoc,Units.inv_mul,one_mul]
      _ = _ := by rw [← comm,mul_assoc,mul_assoc,Units.mul_inv h,mul_one]
  exact
    { odd := X.left _ odd
      corner := ⟨by rw [← mul_assoc,ie],by rw [mul_assoc,← comm,← mul_assoc,ie]⟩
      v := X.i e*(h⁻¹:Wˣ).val
      inverse := X.left _ (X.inverse_odd h odd)
      support := ⟨by rw [← mul_assoc,ie],by rw [mul_assoc,← ci,← mul_assoc,ie]⟩
      vw := by rw [← mul_assoc,mul_assoc (X.i e),← ci,← mul_assoc,ie,mul_assoc,Units.inv_mul,mul_one]
      wv := by rw [← mul_assoc,mul_assoc (X.i e),← comm,← mul_assoc,ie,mul_assoc,Units.mul_inv,mul_one] }

end Fold
end Odd

namespace Moment
namespace MOV
open Odd
universe u
variable {K P W : Type u} [Field K] [Ring P] [Algebra K P] [Ring W] [Algebra K W]
    {D : Diagram (0 : Weyl.Vec K) P}

theorem unmarked_shift [Module.Finite K P] (hilb : Hilbert D)
    (labels : ∀ α : P ≃ₐ[K] P, ∃ u : Pˣ, ∃ σ : Equiv.Perm V,
      ∀ i, α (D.E i) = u.val*D.E (σ i)*(u⁻¹:Pˣ).val)
    (X : Fold K P W) (h : Wˣ) (odd : h.val ∈ X.B) :
    ∃ k : Wˣ, k.val ∈ X.B ∧ X.i (D.E 1)*k.val=k.val*X.i (D.E 1) := by
  apply X.adjust (D.E 1) h odd
  intro α
  obtain ⟨u,σ,e⟩ := labels α
  exact ⟨u,fixed_up_to D (equation hilb) α u _ (e 1)⟩

end MOV
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
