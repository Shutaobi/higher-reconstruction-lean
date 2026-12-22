import HigherReconstruction.DiagonalTowerComplex

/-! The elementwise lifting step for reduction of the pure Koszul
differential modulo a single nonzerodivisor F. It is stated for a
degreewise surjective literal chain map with kernel F times the source.
The degree-one exception retains the actual chosen wedge witness. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulQuotientCycleLift31
open DiagonalTower (Cochain Chain)
universe u v
variable {P : Type u} [CommRing P] {D E : Cochain.{u,v} P}

structure Reduction (F : P) (r : Chain D E) : Prop where
  onto : ∀ i, Function.Surjective (r.app i)
  ker : ∀ i (x : D.X i), r.app i x = 0 ↔ ∃ t : D.X i, F • t = x

variable {F : P} {r : Chain D E}

theorem annihilate (hr : Reduction F r) (i : ℤ) (x : D.X i) :
    r.app i (F • x) = 0 :=
  (hr.ker i (F • x)).mpr ⟨x,rfl⟩

/-- This step applies to exterior degrees at least two, when the ambient
pure Koszul complex is exact both here and at the following degree. -/
theorem positive_exact (hr : Reduction F r) (n : ℤ)
    (hreg : Function.Injective (fun z : D.X (n+1+1+1) => F • z))
    (h₀ : ∀ y : D.X (n+1), D.d (n+1) y = 0 → ∃ z, D.d n z = y)
    (h₁ : ∀ t : D.X (n+1+1), D.d (n+1+1) t = 0 → ∃ u, D.d (n+1) u = t)
    (y : E.X (n+1)) (hy : E.d (n+1) y = 0) :
    ∃ z : E.X n, E.d n z = y := by
  obtain ⟨x,hx⟩ := hr.onto (n+1) y
  have hdx : r.app (n+1+1) (D.d (n+1) x) = 0 := by
    rw [← r.comm, hx, hy]
  obtain ⟨t,ht⟩ := (hr.ker (n+1+1) (D.d (n+1) x)).mp hdx
  have ht0 : D.d (n+1+1) t = 0 := by
    apply hreg
    change F • D.d (n+1+1) t = F • (0 : D.X (n+1+1+1))
    rw [← map_smul, ht, D.dd, smul_zero]
  obtain ⟨u,hu⟩ := h₁ t ht0
  have hcorr : D.d (n+1) (x - F • u) = 0 := by
    rw [map_sub, map_smul, hu, ht, sub_self]
  obtain ⟨z,hz⟩ := h₀ (x - F • u) hcorr
  refine ⟨r.app n z, ?_⟩
  rw [r.comm, hz, map_sub, annihilate hr, sub_zero, hx]

/-- At exterior degree one, the reduction cycle is a boundary plus the
image of the actual multiplication by the Koszul vector a satisfying
d_b(a)=F. That multiplication is the map s in this statement. -/
theorem exceptional_read (hr : Reduction F r) (n : ℤ)
    (h₀ : ∀ y : D.X (n+1), D.d (n+1) y = 0 → ∃ z, D.d n z = y)
    (s : D.X (n+1+1) →ₗ[P] D.X (n+1))
    (hs : ∀ t, D.d (n+1) (s t) = F • t)
    (y : E.X (n+1)) (hy : E.d (n+1) y = 0) :
    ∃ (z : E.X n) (t : D.X (n+1+1)), E.d n z + r.app (n+1) (s t) = y := by
  obtain ⟨x,hx⟩ := hr.onto (n+1) y
  have hdx : r.app (n+1+1) (D.d (n+1) x) = 0 := by
    rw [← r.comm, hx, hy]
  obtain ⟨t,ht⟩ := (hr.ker (n+1+1) (D.d (n+1) x)).mp hdx
  have hcorr : D.d (n+1) (x-s t) = 0 := by
    rw [map_sub, hs, ht, sub_self]
  obtain ⟨z,hz⟩ := h₀ (x-s t) hcorr
  refine ⟨r.app n z, t, ?_⟩
  rw [r.comm, hz, map_sub, sub_add_cancel, hx]

#print axioms annihilate
#print axioms positive_exact
#print axioms exceptional_read
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulQuotientCycleLift31
end
