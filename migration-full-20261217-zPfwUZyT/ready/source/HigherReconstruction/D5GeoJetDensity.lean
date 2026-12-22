import HigherReconstruction.D5QuotientContact
/-! Finite-order quotients of the four-variable ambient ring. Equality
on coordinates already determines maps of these rings over K; in
particular no ambient continuity or lift of an inverse is an input. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Jets22
open V QuotientLift QuotientTangent QuotientContact
open MvPowerSeries (X C constantCoeff)
open Singular (polys subAt ordinary)
universe u
variable {K : Type u} [Field K]
local notation "m" => ordinary K
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open OrdinaryFamilyJet (divideTail ordinary_coordinate_division)

/-- Iterative four-coordinate division gives polynomial representatives
modulo every ordinary adic power, including the zero quotient at n=0. -/
theorem approximate (n : ℕ) (f : S K) : ∃ p ∈ polys K, f-p ∈ m^n := by
  induction n generalizing f with
  | zero => exact ⟨0,(polys K).zero_mem,by simp⟩
  | succ n ih =>
    let c : S K := C (constantCoeff f)
    let g := f-c
    have hg : constantCoeff g = 0 := by simp [g,c]
    choose p hp hr using fun j : V => ih (divideTail j g)
    have poly (j : V) := (polys K).mul_mem (Singular.coord_mem j) (hp j)
    have err (j : V) : X j * (divideTail j g - p j) ∈ m^(n+1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul (show (X j : S K) ∈ m from Ideal.subset_span ⟨j,rfl⟩) (hr j)
    refine ⟨c + (X t*p t + X y*p y + X z*p z + X x*p x),
      (polys K).add_mem (Singular.scalar_mem _) ((polys K).add_mem
        ((polys K).add_mem ((polys K).add_mem (poly t) (poly y)) (poly z)) (poly x)), ?_⟩
    rw [← sub_sub]
    change g - _ ∈ _
    rw [ordinary_coordinate_division g hg]
    have eq : ∀ a b c d : S K, a+b-(c+d) = (a-c)+(b-d) := by intros; abel
    rw [eq,eq,eq,← mul_sub,← mul_sub,← mul_sub,← mul_sub]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (err t) (err y)) (err z)) (err x)

abbrev RingAt (I : Ideal (S K)) := (S K) ⧸ I
def cut (I : Ideal (S K)) : S K →ₐ[K] RingAt I := Ideal.Quotient.mkₐ K I

theorem cut_onto (I : Ideal (S K)) : Function.Surjective (cut I) :=
  Ideal.Quotient.mkₐ_surjective K I

theorem cut_zero {I : Ideal (S K)} {f : S K} : cut I f = 0 ↔ f ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Universal finite-jet test for equality of K-algebra maps. -/
theorem equal_of_coordinates {A : Type*} [CommRing A] [Algebra K A]
    (l r : S K →ₐ[K] A) (h : ∀ j : V, l (X j)=r (X j))
    (n : ℕ) (hl : ∀ f ∈ m^n, l f=0) (hr : ∀ f ∈ m^n, r f=0) (f : S K) : l f = r f := by
  obtain ⟨p,hp,hp'⟩ := approximate n f
  have hl' := hl _ hp'
  have hr' := hr _ hp'
  rw [map_sub,sub_eq_zero] at hl' hr'
  exact hl'.trans ((agree_on_polynomials l r h hp).trans hr'.symm)

end Jets22
end HigherReconstruction.D5Contact.Formal.Geometry
