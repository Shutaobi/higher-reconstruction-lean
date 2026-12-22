import HigherReconstruction.DiagonalEnrichedLeibniz

/-!
# Boundaries form a two-sided graded ideal inside closed maps

The degree convention includes arbitrary integer degrees. In particular
the left product of a cycle with a boundary uses the Koszul sign.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P : ModuleR Q}
variable {D E : Cochain.{u,v} Λ} {n m t : ℤ}

def boundaries (D : Cochain.{u,v} Λ) (n : ℤ) : Submodule Λ (D.X n) :=
  LinearMap.range (atD D (n-1) n (by omega))

theorem boundary_at (x : D.X (n+1)) :
    x ∈ boundaries D (n+1) ↔ ∃ z : D.X n, D.d n z = x := by
  have h (r : ℤ) (e : r+1=n+1) :
      x ∈ LinearMap.range (atD D r (n+1) e) ↔ ∃ z, D.d n z = x := by
    obtain ⟨rfl⟩ : n=r := by omega
    rfl
  exact h _ _

theorem boundary_map (f : Chain D E) (x : D.X n) (hx : x ∈ boundaries D n) :
    f.app n x ∈ boundaries E n := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨z,rfl⟩ := (boundary_at _).mp hx
  exact (boundary_at _).mpr ⟨f.app m z,f.comm _ _⟩

theorem boundary_detect (f : Chain D E) (h : Quasi f) (x : D.X n)
    (hx : D.d n x = 0) (hb : f.app n x ∈ boundaries E n) : x ∈ boundaries D n := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  exact (boundary_at _).mpr (h.detect m x hx ((boundary_at _).mp hb))

theorem boundary_lift (f : Chain D E) (h : Quasi f) (y : E.X n)
    (hy : E.d n y = 0) : ∃ x, D.d n x = 0 ∧ y-f.app n x ∈ boundaries E n := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨x,hx,w,he⟩ := h.lift m y hy
  exact ⟨x,hx,(boundary_at _).mpr ⟨w,by rw [← he,add_sub_cancel_left]⟩⟩

theorem boundary_times (e : n+m=t) {f : (maps N P).X n} {g : (maps M N).X m}
    (hf : f ∈ boundaries (maps N P) n) (hg : (maps M N).d m g = 0) :
    times e f g ∈ boundaries (maps M P) t := by
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, n=j+1 := ⟨n-1,by omega⟩
  obtain ⟨rfl⟩ : j+m+1=t := by omega
  obtain ⟨h,rfl⟩ := (boundary_at _).mp hf
  exact (boundary_at _).mpr ⟨times rfl h g,by rw [times_d,hg,times_zero,twist_zero,add_zero]⟩

theorem times_boundary (e : n+m=t) {f : (maps N P).X n} {g : (maps M N).X m}
    (hf : (maps N P).d n f = 0) (hg : g ∈ boundaries (maps M N) m) :
    times e f g ∈ boundaries (maps M P) t := by
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, m=j+1 := ⟨m-1,by omega⟩
  obtain ⟨rfl⟩ : n+j+1=t := by omega
  obtain ⟨h,rfl⟩ := (boundary_at _).mp hg
  refine (boundary_at _).mpr ⟨twist n (times rfl f h),?_⟩
  rw [twist_map,times_d,hf,zero_times,zero_add]
  unfold twist
  split <;> first | rfl | rw [neg_neg]

#print axioms boundary_at
#print axioms boundary_detect
#print axioms boundary_lift
#print axioms boundary_times
#print axioms times_boundary
end
end HigherReconstruction.DiagonalEnriched
