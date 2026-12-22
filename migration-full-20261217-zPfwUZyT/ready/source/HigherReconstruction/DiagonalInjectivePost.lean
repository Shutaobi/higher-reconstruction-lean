import HigherReconstruction.DiagonalInjectiveInverse

/-! # Postcomposition with a quasi-isomorphism of K-injectives -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n q t : ℤ}


theorem postLinear_quasi (M : ModuleR Q) (i : Natural N P) (hi : i.QuasiIso)
    (hn : KInjective N) (hp : KInjective P) :
    Quasi (postLinear M i) := by
  obtain ⟨g,hg,h₁,h₂⟩ := inverse_via i hi hn hp
  constructor
  · intro n y hy
    have e := boundary_times (zero_add (n+1)) h₂ hy
    rw [sub_times,one_times,times_assoc _ _ (zero_add (n+1)) (zero_add (n+1))] at e
    obtain ⟨a,ha⟩ := (boundary_at _).mp e
    exact ⟨times (zero_add (n+1)) g y,times_closed _ hg hy,a,by
      rw [ha,postLinear_eq,add_sub_cancel]⟩
  · rintro n x hx ⟨a,ha⟩
    have e := boundary_times (zero_add (n+1)) h₁ hx
    rw [sub_times,one_times,times_assoc _ _ (zero_add (n+1)) (zero_add (n+1))] at e
    have h := times_boundary (zero_add (n+1)) hg ((boundary_at _).mpr ⟨a,ha⟩)
    rw [postLinear_eq] at h
    exact (boundary_at _).mp (by simpa only [sub_add_cancel] using
      (boundaries (maps M N) (n+1)).add_mem e h)

#print axioms postLinear_quasi
end
end HigherReconstruction.DiagonalEnriched
