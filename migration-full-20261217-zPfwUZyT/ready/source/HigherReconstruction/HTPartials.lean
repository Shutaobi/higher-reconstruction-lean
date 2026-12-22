import HigherReconstruction.HTCotangent

/-!
# Three or four genuine cotangent coordinates over any residue field of the ambient disk
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Local
open IsLocalRing Singular V Section Height
open MvPowerSeries (X C)
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



namespace Conormal
variable (p : Ideal (S K))
abbrev κ := FractionRing (S K ⧸ p)

def point : S K →+* κ p :=
  (algebraMap (S K ⧸ p) (κ p)).comp (Ideal.Quotient.mk p)

omit [CharZero K] in
theorem through (f : S K) : point p f = 0 ↔ f ∈ p := by
  rw [point,RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

variable {ι : Type*} (j : ι → V)
section OverField
variable {F : Type u} [Field F] (φ : S K →+* F) (hφ : ∀ f, φ f = 0 ↔ f ∈ p)
def partials : Cotangent p F ι where
  π := φ
  fibre := hφ
  D := fun f i => φ (deriv (j i) f)
  zero := by
    funext i
    have h := deriv_C (j i) (0:K)
    rw [map_zero] at h
    rw [h,map_zero];rfl
  plus a b := by funext i;rw [deriv_add,map_add];rfl
  scale a b hb := by
    funext i
    rw [deriv_mul,map_add,map_mul,map_mul,(hφ b).mpr hb,mul_zero,zero_add]
    rfl

omit [CharZero K] in
theorem coordinates [Fintype ι] [DecidableEq ι] (z : ι → S K)
    (h : ∀ i k, deriv (j k) (z i) = if k=i then 1 else 0) (i : ι) :
    (partials p j φ hφ).D (z i) = Pi.basisFun F ι i := by
  funext k
  change φ (deriv (j k) (z i)) = _
  rw [h,Pi.basisFun_apply,Pi.single_apply]
  split <;> simp_all

theorem zero (inc : RingHom.ker (singSection c) ≤ p) :
    (partials p j φ hφ).D (H_c c) = 0 := by
  funext i
  exact (hφ _).mpr (inc (section_dH_zero c _))

end OverField
variable [hp : p.IsPrime]

theorem bound [Fintype ι] [DecidableEq ι] (inc : RingHom.ker (singSection c) ≤ p)
    (z : ι → S K) (hz : ∀ i, z i ∈ p) (dz : ∀ i k, deriv (j k) (z i) = if k=i then 1 else 0)
    {d : ℕ} (a : Fin d → S K) (ha : ∀ i, a i ∈ p)
    (gen : ∀ y ∈ p, At p (equation c ⊔ Ideal.span (Set.range a)) y) : Fintype.card ι ≤ d :=
  (partials p j (point p) (through p)).lower (inc (section_H_zero c)) (zero c p j (point p) (through p) inc) z hz
    (coordinates p j (point p) (through p) z dz) a ha gen

#print axioms bound
end Conormal

end HigherReconstruction.D5Contact.Formal.Geometry.Local

