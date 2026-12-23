import HigherReconstruction.D5GeoPointEquation
import HigherReconstruction.HHPeriodTakahashi
import Mathlib.LinearAlgebra.Isomorphisms

/-! Descent to the specified free cover, over the author's actual H_c.
Order the even exterior basis with the empty set first, and the odd one with
{t} first. The input D₀,D₁ and ε₀,ε₁ must be the reductions of the same
Koszul differential and wedges in those bases. The theorem constructs the
residue action; it does not assume a stable map, a nonfree representative,
or an equality between the residue field and a maximal CM module. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8000
namespace HigherReconstruction.D5Contact.Formal.Geometry.First
open HigherReconstruction.Periodic
open scoped Pointwise
attribute [local instance] Moment.Transfer.local_ring Moment.Transfer.noeth

abbrev originalPVCoord22 {K : Type} [Field K] (c : K) (i : Formal.V) : Local.BaseRing c :=
  Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.X i)

private theorem pv_coord_span22 {K : Type} [Field K] [CharZero K] (c : K) :
    IsLocalRing.maximalIdeal (Local.BaseRing c) = Ideal.span (Set.range (originalPVCoord22 c)) := by
  calc
    _ = Affine.maximal c := (IsLocalRing.eq_maximalIdeal (Affine.germ_maximal c)).symm
    _ = _ := by
      change (Ideal.span (Set.range (MvPowerSeries.X : Formal.V → S K))).map _ = _
      rw [Ideal.map_span]
      exact congrArg Ideal.span (Set.range_comp
        (Ideal.Quotient.mk (Local.equation c)) (MvPowerSeries.X : Formal.V → S K)).symm

private theorem pv_coord_nonzero22 {K : Type} [Field K] [CharZero K] (c : K) (i : Formal.V) :
    originalPVCoord22 c i ≠ 0 := by
  intro hz
  have hm : (MvPowerSeries.X i : S K) ∈ Local.equation c := Ideal.Quotient.eq_zero_iff_mem.mp hz
  have le : Local.equation c ≤ (Singular.ordinary K)^2 :=
    ((Singular.ordinary K)^2).span_singleton_le_iff_mem.mpr (QuotientLift.H_c_in_m2 c)
  have h := OrdinaryFamilyJet.order_ordinary (le hm)
  have ho : (MvPowerSeries.X i : S K).order = 1 := by
    unfold MvPowerSeries.X
    rw [MvPowerSeries.order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single, Nat.cast_one]
  rw [ho] at h
  exact (by decide : ¬ ((2 : ℕ) : ℕ∞) ≤ 1) h

abbrev OriginalPVSpace22 {K : Type} [Field K] (c : K) := Fin 8 → Local.BaseRing c

/-- Fixed local coordinate submodule; elaborated once over an arbitrary local ring. -/
abbrev originalPVEightMaximal22 (A : Type) [CommRing A] [IsLocalRing A] :
    Submodule A (Fin 8 → A) :=
  IsLocalRing.maximalIdeal A • (⊤ : Submodule A (Fin 8 → A))

/-- Coordinate vector of the first odd basis element, the singleton {t}. -/
abbrev originalPVEightFirst22 (A : Type) [CommRing A] : Fin 8 → A :=
  Pi.single (0 : Fin 8) (1 : A)

universe v
/-- The finite input is on the two actual parity blocks. Use the presentation
of ρ.T Y induced by the specified PV representative, not a new free cover.
No arbitrary map End(k) → stableEnd(N), stable vanishing or generation is
passed as a hypothesis. -/
def originalHcPVResidueFromParity22 {K : Type} [Field K] [CharZero K] (c : K)
    {O : Type v} (ρ : Cat.Rep K (Local.BaseRing c) O) (Y : O)
    (D₀ D₁ : Module.End (Local.BaseRing c) (OriginalPVSpace22 c))
    (ε₀ ε₁ : Formal.V → Module.End (Local.BaseRing c) (OriginalPVSpace22 c))
    (π : OriginalPVSpace22 c →ₗ[Local.BaseRing c] ρ.T Y) (onto : Function.Surjective π)
    (present : LinearMap.range D₁ = LinearMap.ker π)
    (sq : D₀.comp D₁ = 0)
    (even : ∀ i, D₁.comp (ε₀ i) + (ε₁ i).comp D₀ = originalPVCoord22 c i •
      (LinearMap.id : Module.End (Local.BaseRing c) (OriginalPVSpace22 c)))
    (minimal : LinearMap.range D₁ ≤ originalPVEightMaximal22 (Local.BaseRing c))
    (entry : D₁ (originalPVEightFirst22 (Local.BaseRing c)) 0 = originalPVCoord22 c .t) : ρ.Residue Y := by
  let R := Local.BaseRing c
  let C := ρ.freeCover Y
  have descend : LinearMap.ker π ≤ LinearMap.ker D₀ := by
    rw [← present]
    rintro _ ⟨x,rfl⟩
    exact LinearMap.congr_fun sq x
  let e := π.quotKerEquivOfSurjective onto
  let down := ((LinearMap.ker π).liftQ D₀ descend).comp e.symm.toLinearMap
  have downπ (x : OriginalPVSpace22 c) : down (π x) = D₀ x := by
    have h : e.symm (π x) = (LinearMap.ker π).mkQ x :=
      e.symm_apply_apply ((LinearMap.ker π).mkQ x)
    exact congrArg (fun v => (LinearMap.ker π).liftQ D₀ descend v) h
  have vanish (w : OriginalPVSpace22 c) : π (D₁ w) = 0 := by
    change D₁ w ∈ LinearMap.ker π
    rw [← present]
    exact ⟨w,rfl⟩
  have factors (i : Formal.V) :
      (π.comp (ε₁ i)).comp down = originalPVCoord22 c i • LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := onto y
    change π ((ε₁ i) (down (π x))) = originalPVCoord22 c i • π x
    rw [downπ]
    have h := congrArg (fun z => π z) (LinearMap.congr_fun (even i) x)
    change π (D₁ (ε₀ i x) + ε₁ i (D₀ x)) = π (originalPVCoord22 c i • x) at h
    rw [map_add, vanish, zero_add, π.map_smul] at h
    exact h
  let f := LinearMap.toSpanSingleton R C.stable C.identity
  have kill : IsLocalRing.maximalIdeal R ≤ LinearMap.ker f := by
    rw [pv_coord_span22 c]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change originalPVCoord22 c i • C.freePart.mkQ (LinearMap.id : Module.End R (ρ.T Y)) = 0
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero C.freePart).mpr
      ((C.through _).mpr ⟨8,down,π.comp (ε₁ i),factors i⟩)
  let m := IsLocalRing.maximalIdeal R
  let actScalar := m.liftQ f kill
  let ev : Module.End R (R ⧸ m) →ₗ[R] (R ⧸ m) :=
    { toFun := fun g => g 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine { act := actScalar.comp ev, unit := ?_, nz := ?_ }
  · change (1 : R) • C.identity = C.identity
    exact one_smul _ _
  · intro bad
    change C.freePart.mkQ (LinearMap.id : Module.End R (ρ.T Y)) = 0 at bad
    obtain ⟨s,hs⟩ := (Submodule.Quotient.mk_eq_zero C.freePart).mp bad
    change C.π.comp s = LinearMap.id at hs
    letI := Module.Projective.of_split _ _ hs
    obtain ⟨b,hb⟩ := Module.projective_lifting_property π LinearMap.id onto
    have ker : LinearMap.ker π = ⊥ := Support.split_ker π b hb (present ▸ minimal)
    have h0 (x : OriginalPVSpace22 c) : D₁ x = 0 := by
      have h : D₁ x ∈ LinearMap.ker π := vanish x
      rw [ker] at h
      exact h
    apply pv_coord_nonzero22 c .t
    exact entry.symm.trans (congrFun (h0 (originalPVEightFirst22 (Local.BaseRing c))) 0)

end HigherReconstruction.D5Contact.Formal.Geometry.First
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.First.originalHcPVResidueFromParity22
