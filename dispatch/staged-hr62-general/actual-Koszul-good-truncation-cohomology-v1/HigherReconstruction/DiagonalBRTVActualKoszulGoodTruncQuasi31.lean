import HigherReconstruction.DiagonalBRTVActualKoszulGoodTruncAction31

/-! Exact cohomological good truncation test with the actual native
cochain differential, natural quotient and genuine K-action. The
quotient preserves cohomology from the cut on and is a quasi-iso
when the actual source is acyclic below the cut. This does not
construct a semi-free resolution or assert a derived equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalTower DiagonalEnriched BoundedCoh
universe u v
variable {R : Type u} [CommRing R]
set_option maxRecDepth 4300

private theorem nativeGoodTruncDInto_atD31 (D : Cochain.{u,v} R) {i j : ℤ} (e : j+1=i) :
    nativeGoodTruncDInto31 D e = atD D j i e := by
  subst i
  rfl

theorem nativeGoodTruncBoundaries_eq31 (D : Cochain.{u,v} R) (i : ℤ) :
    nativeGoodTruncBoundaries31 D i = boundaries D i := by
  unfold nativeGoodTruncBoundaries31 boundaries
  rw [nativeGoodTruncDInto_atD31]

private theorem nativeGoodTruncIdeal_le_boundary31 (D : Cochain.{u,v} R) {a i : ℤ} (h : a ≤ i) :
    nativeGoodTruncIdeal31 D a i ≤ boundaries D i := by
  have hn : ¬i<a := by omega
  rw [nativeGoodTruncIdeal31,if_neg hn]
  by_cases hi : i=a
  · rw [if_pos hi,nativeGoodTruncBoundaries_eq31]
  · rw [if_neg hi]
    exact bot_le

theorem nativeGoodTruncProj_boundary_detect31 (D : Cochain.{u,v} R) {a i : ℤ} (hi : a ≤ i)
    (x : D.X i) (h : (nativeGoodTruncProj31 D a).app i x ∈ boundaries (nativeGoodTruncCochain31 D a) i) :
    x ∈ boundaries D i := by
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i=j+1 := ⟨i-1,by omega⟩
  obtain ⟨z,hz⟩ := (boundary_at _).mp h
  obtain ⟨w,rfl⟩ := nativeGoodTruncProj_surj31 D a j z
  change (nativeGoodTruncIdeal31 D a (j+1)).mkQ (D.d j w) =
    (nativeGoodTruncIdeal31 D a (j+1)).mkQ x at hz
  have hcut : x-D.d j w ∈ nativeGoodTruncIdeal31 D a (j+1) :=
    (Submodule.Quotient.eq _).mp hz.symm
  have h₁ := nativeGoodTruncIdeal_le_boundary31 D hi hcut
  have h₂ : D.d j w ∈ boundaries D (j+1) := (boundary_at _).mpr ⟨w,rfl⟩
  have hsum := (boundaries D (j+1)).add_mem h₁ h₂
  rwa [sub_add_cancel] at hsum

theorem nativeGoodTruncProj_cycle_lift31 (D : Cochain.{u,v} R) {a i : ℤ} (hi : a ≤ i)
    (y : (nativeGoodTruncCochain31 D a).X i) (hy : (nativeGoodTruncCochain31 D a).d i y = 0) :
    ∃ x, D.d i x = 0 ∧ (nativeGoodTruncProj31 D a).app i x = y := by
  obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 D a i y
  change (nativeGoodTruncIdeal31 D a (i+1)).mkQ (D.d i x) = 0 at hy
  have hm := (Submodule.Quotient.mk_eq_zero _).mp hy
  have hl : ¬ i+1 < a := by omega
  have he : i+1 ≠ a := by omega
  rw [nativeGoodTruncIdeal31,if_neg hl,if_neg he,Submodule.mem_bot] at hm
  exact ⟨x,hm,rfl⟩

theorem nativeGoodTruncProj_quasi31 (D : Cochain.{u,v} R) (a : ℤ)
    (below : ∀ i : ℤ, i < a → ∀ x : D.X i, D.d i x = 0 → x ∈ boundaries D i) :
    Quasi (nativeGoodTruncProj31 D a) where
  lift j y hy := by
    by_cases h : a ≤ j+1
    · obtain ⟨x,hx,he⟩ := nativeGoodTruncProj_cycle_lift31 D h y hy
      exact ⟨x,hx,0,by rw [map_zero,add_zero,he]⟩
    · have hj : j+1 < a := by omega
      have hz : y = 0 := @Subsingleton.elim _ (nativeGoodTruncCochain_below31 D hj) y 0
      exact ⟨0,map_zero _,0,by simpa only [map_zero,add_zero] using hz.symm⟩
  detect j x hx := by
    rintro ⟨w,hw⟩
    by_cases h : a ≤ j+1
    · exact (boundary_at _).mp
        (nativeGoodTruncProj_boundary_detect31 D h x ((boundary_at _).mpr ⟨w,hw⟩))
    · exact (boundary_at _).mp (below _ (by omega) x hx)

variable {k I : Type u} [Field k] {F : P k I}
theorem actualKoszulGoodTruncProj_quasi31 (X : KoszulBounded31 F) (a : ℤ)
    (below : ∀ i : ℤ, i < a → ∀ x : X.base.cochain.X i,
      X.base.cochain.d i x = 0 → x ∈ boundaries X.base.cochain i) :
    (KoszulBounded31.quasi31 F) (actualKoszulGoodTruncProj31 X a) :=
  nativeGoodTruncProj_quasi31 X.base.cochain a below

#print axioms nativeGoodTruncBoundaries_eq31
#print axioms nativeGoodTruncProj_boundary_detect31
#print axioms nativeGoodTruncProj_cycle_lift31
#print axioms nativeGoodTruncProj_quasi31
#print axioms actualKoszulGoodTruncProj_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
