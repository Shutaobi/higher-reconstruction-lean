import HigherReconstruction.D5WeightCancellation
import Mathlib.Tactic.IntervalCases

/-!
# Closing the §8 separation after the ordinary leading comparison

No arbitrary weighted data are supplied: the four graded coordinate
jets are reified from actual coefficients. The separate remaining
ordinary input is that the four linear diagonal coefficients are nonzero.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace OrdinarySeparation

open HigherReconstruction.D5Contact
open MvPowerSeries (C X monomial)
open V
open Leading (Data LeadingInput Preserves)
open Singular (linearJet subAt ordinary)
variable {K : Type*} [Field K]
local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 8192

def wt1 : Finset Ix := {⟨1,0,0,0⟩}
def wt4 : Finset Ix := {⟨0,1,0,0⟩,⟨4,0,0,0⟩}
def wt6 : Finset Ix := {⟨0,0,1,0⟩,⟨6,0,0,0⟩,⟨2,1,0,0⟩}
def wt8 : Finset Ix := {⟨0,0,0,1⟩,⟨8,0,0,0⟩,⟨4,1,0,0⟩,⟨0,2,0,0⟩,⟨2,0,1,0⟩}

theorem wt1_spec (i : Ix) : i ∈ wt1 ↔ weight i=1 := by
  rcases i with ⟨a,b,c,d⟩
  simp only [wt1,Finset.mem_singleton,Ix.mk.injEq,weight]
  omega

theorem wt4_spec (i : Ix) : i ∈ wt4 ↔ weight i=4 := by
  rcases i with ⟨a,b,c,d⟩
  simp only [wt4,Finset.mem_insert,Finset.mem_singleton,Ix.mk.injEq,weight]
  constructor
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) <;> decide
  · intro he
    have hD : d=0 := by omega
    have hC : c=0 := by omega
    have hB : b≤1 := by omega
    interval_cases b <;> omega

theorem wt6_spec (i : Ix) : i ∈ wt6 ↔ weight i=6 := by
  rcases i with ⟨a,b,c,d⟩
  simp only [wt6,Finset.mem_insert,Finset.mem_singleton,Ix.mk.injEq,weight]
  constructor
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) <;> decide
  · intro he
    have hD : d=0 := by omega
    have hC : c≤1 := by omega
    have hB : b≤1 := by omega
    interval_cases c <;> interval_cases b <;> omega

theorem wt8_spec (i : Ix) : i ∈ wt8 ↔ weight i=8 := by
  rcases i with ⟨a,b,c,d⟩
  simp only [wt8,Finset.mem_insert,Finset.mem_singleton,Ix.mk.injEq,weight]
  constructor
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) <;> decide
  · intro he
    have hD : d≤1 := by omega
    have hC : c≤1 := by omega
    have hB : b≤2 := by omega
    interval_cases d <;> interval_cases c <;> interval_cases b <;> omega

def jetMon (E : Finset Ix) (f : S K) : S K :=
  ∑ i ∈ E, monomial (exponent i) (table f i)

theorem mon_table (f : S K) (i j : Ix) :
    table (monomial (exponent i) (table f i)) j = if j=i then table f j else 0 := by
  by_cases he : j=i
  · subst j; rw [if_pos rfl]
    exact MvPowerSeries.coeff_monomial_same _ _
  · rw [if_neg he]
    exact MvPowerSeries.coeff_monomial_ne (fun h => he (by simpa using congrArg readExp h)) _

theorem jetMon_table (E : Finset Ix) (f : S K) (i : Ix) :
    table (jetMon E f) i = if i ∈ E then table f i else 0 := by
  change MvPowerSeries.coeff (exponent i) (jetMon E f) = _
  rw [jetMon,map_sum]
  change (∑ j ∈ E, table (monomial (exponent j) (table f j)) i) = _
  simp only [mon_table,Finset.sum_ite_eq]

theorem jetMon_near {n : ℕ} {E : Finset Ix} {f : S K}
    (hE : ∀ i, i ∈ E ↔ weight i=n) (h : f ∈ W n) : f-jetMon E f ∈ W (n+1) := by
  intro j hj
  rw [map_sub,sub_eq_zero,← exponent_read j]
  change table f (readExp j) = table (jetMon E f) (readExp j)
  rw [jetMon_table]
  by_cases hi : wt j=n
  · rw [if_pos ((hE _).mpr hi)]
  · rw [if_neg (fun hmem => hi ((hE _).mp hmem))]
    change MvPowerSeries.coeff (exponent (readExp j)) f = 0
    rw [exponent_read]
    exact h j (by omega)

def triangularData (u : S K) (φ : S K →ₐ[K] S K) : Data K where
  lam := table (φ 𝕋) ⟨1,0,0,0⟩
  a := table (φ 𝕐) ⟨0,1,0,0⟩
  b := table (φ 𝕐) ⟨4,0,0,0⟩
  c := table (φ ℤz) ⟨0,0,1,0⟩
  d := table (φ 𝕏) ⟨0,0,0,1⟩
  u := MvPowerSeries.constantCoeff u
  r₀ := table (φ ℤz) ⟨6,0,0,0⟩
  r₁ := table (φ ℤz) ⟨2,1,0,0⟩
  s₀ := table (φ 𝕏) ⟨8,0,0,0⟩
  s₁ := table (φ 𝕏) ⟨4,1,0,0⟩
  s₂ := table (φ 𝕏) ⟨0,2,0,0⟩
  s₃ := table (φ 𝕏) ⟨2,0,1,0⟩

theorem triangularInput_of_preserves (u : S K) (φ : S K →ₐ[K] S K)
    (hW : Preserves φ) : LeadingInput (triangularData u φ) u φ := by
  let p := triangularData u φ
  have ht := jetMon_near wt1_spec (hW _ _ Leading.var_t_weight.le)
  have hy := jetMon_near wt4_spec (hW _ _ Leading.var_y_weight.le)
  have hz := jetMon_near wt6_spec (hW _ _ Leading.var_z_weight.le)
  have hx := jetMon_near wt8_spec (hW _ _ Leading.var_x_weight.le)
  have bet : jetMon wt1 (φ 𝕋) = C p.lam*𝕋 := by
    simp [jetMon,wt1,p,triangularData,monomial_factor,mul_comm]
  have bey : jetMon wt4 (φ 𝕐) = (p.map C).yimage 𝕋 𝕐 := by
    simp [jetMon,wt4,p,triangularData,monomial_factor,Leading.Data.map,Leading.Data.yimage]
    ring
  have bez : jetMon wt6 (φ ℤz) = C p.c*ℤz+(p.map C).ztail 𝕋 𝕐 := by
    simp [jetMon,wt6,p,triangularData,monomial_factor,Leading.Data.map,Leading.Data.ztail]
    ring
  have bex : jetMon wt8 (φ 𝕏) = C p.d*𝕏+(p.map C).xtail 𝕋 𝕐 ℤz := by
    simp [jetMon,wt8,p,triangularData,monomial_factor,Leading.Data.map,Leading.Data.xtail]
    ring
  rw [bet] at ht
  rw [bey] at hy
  rw [bez] at hz
  rw [bex] at hx
  refine ⟨?_,ht,hy,hz,hx⟩
  apply WeightCancellation.t_weight_of_constant_zero
  simp [triangularData,MvPowerSeries.constantCoeff_C]

/-- Actual contact mod m²³ implies equal parameters given the four
ordinary diagonal conditions and the genuine inverse substitution.
No weighted triangularity or associated-graded identity is a premise. -/
theorem distinguish_of_diagonal [CharZero K] {u : S K} (hu : IsUnit u)
    (a b : V → S K) (ha : ∀ j, MvPowerSeries.constantCoeff (a j)=0)
    (hb : ∀ j, MvPowerSeries.constantCoeff (b j)=0)
    (hinv : ∀ j, subAt b hb (subAt a ha (X j)) = X j)
    (hd : ∀ j, linearJet (subAt a ha) j j ≠ 0) {c c' : K}
    (he : u*subAt a ha (H_c c)-H_c c' ∈ (ordinary K)^23) : c=c' := by
  have hW := WeightCancellation.preserves_of_contact_with_diagonal hu a b ha hb hinv hd he
  exact Leading.distinguish_filtered hu (triangularInput_of_preserves u _ hW) hW
    (Singular.ordinary_pow_le_weight 23 he)

end OrdinarySeparation
end HigherReconstruction.D5Contact.Formal

