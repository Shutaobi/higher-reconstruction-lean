import HigherReconstruction.D5Jet

/-!
# First variation, before conjugating by the vector field

An alternative to constructing the finite exp(−cV): the displacement of δ
lies in weight 22, so the orbit of H+cδ is quadratic. Its extra term Lδ
is contact-trivial because δ = VH + K, L kills K, and [L,V] is first-order.
Here L is the logarithm and all terms live in the weighted jet ring.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal
open HigherReconstruction.D5Log
open HigherReconstruction.D5Log.Contact
open MvPowerSeries (C X)
open V
variable {K : Type*} [Field K]

theorem W_anti {m n : ℕ} (h : m ≤ n) : W (K := K) n ≤ W m :=
  fun _ hf i hi => hf i (hi.trans_le h)

def jetV (a : J K) : J K := π (fieldV (Classical.choose (π_surj a)))

theorem jetV_π (f : S K) : jetV (π f) = π (fieldV f) := by
  have hd := (π_eq _ _).mp (Classical.choose_spec (π_surj (π f)))
  have he := fieldV_raises hd
  rw [fieldV_sub] at he
  exact (π_eq _ _).mpr (W_anti (by decide : 23 ≤ 23 + 5) he)

theorem jetV_high {f : S K} (hf : f ∈ W 18) : jetV (π f) = 0 := by
  rw [jetV_π, π_zero]
  exact fieldV_raises hf

theorem jetV_add (a b : J K) : jetV (a+b) = jetV a + jetV b := by
  obtain ⟨f,rfl⟩ := π_surj a
  obtain ⟨g,rfl⟩ := π_surj b
  rw [← map_add, jetV_π, fieldV_add, map_add, jetV_π, jetV_π]

theorem jetV_sub (a b : J K) : jetV (a-b) = jetV a - jetV b := by
  obtain ⟨f,rfl⟩ := π_surj a
  obtain ⟨g,rfl⟩ := π_surj b
  rw [← map_sub, jetV_π, fieldV_sub, map_sub, jetV_π, jetV_π]

theorem jetV_mul (a b : J K) : jetV (a*b) = jetV a * b + a * jetV b := by
  obtain ⟨f,rfl⟩ := π_surj a
  obtain ⟨g,rfl⟩ := π_surj b
  rw [← map_mul, jetV_π, fieldV_mul, map_add, map_mul, map_mul, jetV_π, jetV_π]

theorem jetV_const (a : K) : jetV (algebraMap K (J K) a) = 0 := by
  rw [← π_C, jetV_π, fieldV_C, map_zero]

theorem jetV_zero : jetV (0 : J K) = 0 := by
  simpa using jetV_const (0 : K)

theorem jetV_smul (k : K) (a : J K) : jetV (k • a) = k • jetV a := by
  rw [show k • a = algebraMap K (J K) k * a from Algebra.smul_def k a,
    jetV_mul, jetV_const, zero_mul, zero_add]
  exact (Algebra.smul_def k (jetV a)).symm

/-- Compute the commutator as a relative derivation. -/
theorem bracket {D : S K → J K} (hD : Relative π D) :
    Relative π (fun f => D (fieldV f) - jetV (D f)) where
  add := by
    intro a b
    rw [fieldV_add, hD.add, hD.add, jetV_add]; ring
  mul := by
    intro a b
    rw [fieldV_mul, hD.add, hD.mul, hD.mul, hD.mul, jetV_add, jetV_mul, jetV_mul,
      jetV_π, jetV_π]; ring
  const := by
    intro a
    have hd : D 0 = 0 := by simpa using hD.const 0
    rw [fieldV_C, hD.const, hd, jetV_zero, sub_self]

theorem derivative_contact {L : J K → J K}
    (hd : Relative π (fun f : S K => L (π f) - π f * L 1))
    (hz : jetV (L (π H)) = 0) : L (π (fieldV H)) ∈ Tjet := by
  have h := relative_mem (bracket hd)
  change L (π (fieldV H)) - π (fieldV H) * L 1 -
    jetV (L (π H) - π H * L 1) ∈ Tjet at h
  rw [jetV_sub, jetV_mul, hz, jetV_π] at h
  have haux := Ideal.sub_mem _ h (Ideal.mul_mem_right (jetV (L 1)) _ H_mem)
  convert haux using 1
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem δ_weight : (δ : S K) ∈ W 21 :=
  normal_above (p := delta) (d := 11) (by decide +kernel)

theorem δ_jet [CharZero K] : π (δ : S K) = π (fieldV H) + π residual := by
  have h : π ((δ : S K) - fieldV H) = π residual :=
    (π_eq _ _).mpr removed
  rw [map_sub] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end HigherReconstruction.D5Contact.Formal

