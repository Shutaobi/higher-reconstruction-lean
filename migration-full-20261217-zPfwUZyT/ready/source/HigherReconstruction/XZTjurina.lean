import HigherReconstruction.XZLocalDual

/-!
# Tjurina comparison in the concrete iterated formal series ring

The derivatives are evaluated by the coefficient formulas. Reduction
of the actual square-zero ring is compared to the quotient by the
equation and its three partial derivatives, through explicit ring maps.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.XZ
open PowerSeries
universe u
variable {A : Type u} [CommRing A] {k : Type u} [Field k]

def deriv (f : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => (n+1) • coeff (n+1) f

@[simp] theorem deriv_zero : deriv (0 : PowerSeries A) = 0 := by
  apply PowerSeries.ext; intro n; simp [deriv]
@[simp] theorem deriv_X : deriv (X : PowerSeries A) = 1 := by
  apply PowerSeries.ext; intro n; cases n <;> simp [deriv,coeff_X,coeff_one]
@[simp] theorem deriv_C (a : A) : deriv (C a) = 0 := by
  apply PowerSeries.ext; intro n; simp [deriv]

def dx (f : R3 k) : R3 k := deriv f
def dz (f : R3 k) : R3 k := PowerSeries.mk fun n => deriv (coeff n f)
def dy (f : R3 k) : R3 k :=
  PowerSeries.mk fun n => PowerSeries.mk fun i => deriv (coeff i (coeff n f))

def equation (k : Type u) [Field k] : R3 k := X₁ k * X₂ k

theorem equation_coeff (n : ℕ) : coeff n (equation k) =
    if n=1 then (X : PowerSeries (PowerSeries k)) else 0 := by
  rw [equation,X₁,X₂,mul_comm,coeff_C_mul,coeff_X]
  split <;> simp

theorem partial_x (k : Type u) [Field k] : dx (equation k) = X₂ k := by
  apply PowerSeries.ext; intro n; cases n <;>
    simp [dx,deriv,equation_coeff,X₂,coeff_C]

theorem partial_z (k : Type u) [Field k] : dz (equation k) = X₁ k := by
  apply PowerSeries.ext; intro n
  by_cases h : n=1 <;> simp [dz,equation_coeff,X₁,coeff_X,h]

theorem partial_y (k : Type u) [Field k] : dy (equation k) = 0 := by
  apply PowerSeries.ext; intro n
  rw [dy,coeff_mk,map_zero]
  apply PowerSeries.ext; intro i
  apply PowerSeries.ext; intro j
  by_cases h : n=1 <;> by_cases g : i=1 <;> simp [equation_coeff,coeff_X,h,g,deriv]

def jac (k : Type u) [Field k] : Ideal (R3 k) :=
  Ideal.span {equation k,dx (equation k),dz (equation k),dy (equation k)}

def restrictAxis : R3 k →+* PowerSeries k := constantCoeff.comp constantCoeff

theorem restrictAxis_surjective : Function.Surjective (restrictAxis (k := k)) := by
  intro f; exact ⟨C (C f),by simp [restrictAxis]⟩

theorem restrictAxis_kernel (f : R3 k) :
    restrictAxis f = 0 ↔ ∃ a b, f = X₁ k*a + X₂ k*b := by
  constructor
  · intro h
    change constantCoeff (constantCoeff f) = 0 at h
    obtain ⟨b,hb⟩ := X_dvd_iff.mpr h
    obtain ⟨a,ha⟩ := peel f
    rw [hb,map_mul] at ha
    exact ⟨a,C b,ha⟩
  · rintro ⟨a,b,rfl⟩; simp [X₁,X₂,restrictAxis]

theorem jac_ker (k : Type u) [Field k] : jac k = RingHom.ker restrictAxis := by
  rw [jac,partial_x,partial_z,partial_y]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl <;>
      simp [RingHom.mem_ker,restrictAxis,equation,X₁,X₂]
  · intro f hf
    obtain ⟨a,b,rfl⟩ := (restrictAxis_kernel f).mp (RingHom.mem_ker.mp hf)
    let J := Ideal.span ({equation k,X₂ k,X₁ k,0} : Set (R3 k))
    have hx : X₁ k ∈ J := Ideal.subset_span (by simp)
    have hz : X₂ k ∈ J := Ideal.subset_span (by simp)
    exact J.add_mem (J.mul_mem_right a hx) (J.mul_mem_right b hz)

abbrev Tjurina (k : Type u) [Field k] := R3 k ⧸ jac k

def tjurinaEquiv (k : Type u) [Field k] : Tjurina k ≃+* PowerSeries k :=
  (Ideal.quotEquivOfEq (jac_ker k)).trans (RingHom.quotientKerEquivOfSurjective
    (restrictAxis_surjective (k := k)))

def reductionToTjurina (k : Type u) [Field k] : Reduced k ≃+* Tjurina k :=
  (reducedEquiv k).trans (tjurinaEquiv k).symm

theorem axis_identification (k : Type u) [Field k] (f : R3 k) :
    tjurinaEquiv k (Ideal.Quotient.mk (jac k) f) = restrictAxis f := by
  rw [tjurinaEquiv,RingEquiv.trans_apply]
  exact RingHom.quotientKerEquivOfSurjective_apply_mk restrictAxis_surjective f

#print axioms partial_x
#print axioms partial_z
#print axioms partial_y
#print axioms jac_ker
#print axioms reductionToTjurina
#print axioms axis_identification
end HigherReconstruction.AbsoluteFixture.XZ
