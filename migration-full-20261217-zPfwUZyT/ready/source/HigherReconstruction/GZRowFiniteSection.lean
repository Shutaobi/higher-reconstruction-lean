import HigherReconstruction.GZRowFiniteTranspose

/-! A row-finite section on the actual image of a row-finite map.
No canonical choice of section, or compatibility with extra actions, is asserted. -/
noncomputable section
namespace HigherReconstruction.PCDual.RowFinite
open Finsupp

variable {k I J : Type*} [Field k]

theorem transpose_section (rows : J → (I →₀ k)) :
    ∃ cols : I → (J →₀ k), ∀ t : J →₀ k,
      transpose rows (transpose cols (transpose rows t)) = transpose rows t := by
  let S := transpose rows
  obtain ⟨r,hr⟩ := (LinearMap.id : LinearMap.range S →ₗ[k] LinearMap.range S).exists_extend
  have hrow (i : I) : ∃ e : J →₀ k, S e = (r (single i 1) : I →₀ k) :=
    (r (single i 1)).property
  choose cols hcols using hrow
  refine ⟨cols,?_⟩
  have he : S.comp (transpose cols) = (LinearMap.range S).subtype.comp r := by
    ext i j
    change S (transpose cols (single i 1)) j = (r (single i 1) : I →₀ k) j
    rw [transpose_single,one_smul]
    exact congrArg (fun x : I →₀ k => x j) (hcols i)
  intro t
  let u : LinearMap.range S := ⟨S t,⟨t,rfl⟩⟩
  change S (transpose cols (S t)) = S t
  have hu : r (S t) = u := LinearMap.congr_fun hr u
  exact (LinearMap.congr_fun he (S t)).trans (congrArg Subtype.val hu)

theorem row_finite_section (rows : J → (I →₀ k)) :
    ∃ cols : I → (J →₀ k), ∀ y ∈ Set.range (act rows), act rows (act cols y) = y := by
  obtain ⟨cols,hcols⟩ := transpose_section rows
  refine ⟨cols,?_⟩
  intro y hy
  apply (range_iff rows y).mp at hy
  funext j
  let t : J →₀ k := single j 1
  let S := transpose rows
  let B := transpose cols
  have hk : B (S t) - t ∈ LinearMap.ker S := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub, hcols t,sub_self]
  have h := hy _ hk
  rw [map_sub,sub_eq_zero] at h
  change pair (act cols y) (rows j) = y j
  have ht : S t = rows j := by simp [S,t]
  rw [← ht,pairing, LinearMap.comp_apply]
  simpa [B,t] using h

#print axioms transpose_section
#print axioms row_finite_section
end HigherReconstruction.PCDual.RowFinite
