import HigherReconstruction.DiagonalBRTVNativePerfectPullback31
import HigherReconstruction.DiagonalAcyclic
import Mathlib.Algebra.Module.Projective

/-! Native bounded complexes of projectives are K-projective in the
elementary form needed here: a chain map into an actual acyclic
complex has a literal R-linear null-homotopy. The proof lifts across
each surjection onto cycles, then descends through the real bounds
of P. No projectivity is assumed of the terms of the acyclic target. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower (Chain)
open DiagonalClasses (cycles)
open DiagonalEnriched (Acyclic)
universe u
variable {R : Type u} [CommRing R] {P C : BoundedCoh R}

private def nativeDIntoCycles31 (C : BoundedCoh R) (i : ℤ) :
    C.cochain.X i →ₗ[R] cycles C.cochain (i+1) :=
  (C.cochain.d i).codRestrict (cycles C.cochain (i+1))
    (fun x => LinearMap.mem_ker.mpr (C.cochain.dd i x))

private theorem nativeDIntoCycles_surj31 (C : BoundedCoh R) (hC : Acyclic C.cochain) (i : ℤ) :
    Function.Surjective (nativeDIntoCycles31 C i) := by
  intro y
  obtain ⟨x,hx⟩ := hC i y.val y.property
  exact ⟨x,Subtype.ext hx⟩

private theorem nativeProjectiveHomotopy_step31 (f : Chain P.cochain C.cochain)
    (hP : NativeBoundedProjective31 P) (hC : Acyclic C.cochain)
    (H : ∀ i, P.cochain.X (i+1) →ₗ[R] C.cochain.X i) (i : ℤ)
    (hn : ∀ x, f.app (i+1+1) x =
      C.cochain.d (i+1) (H (i+1) x) + H (i+1+1) (P.cochain.d (i+1+1) x)) :
    ∃ L : P.cochain.X (i+1) →ₗ[R] C.cochain.X i,
      ∀ x, f.app (i+1) x = C.cochain.d i (L x) + H (i+1) (P.cochain.d (i+1) x) := by
  let D := f.app (i+1) - (H (i+1)).comp (P.cochain.d (i+1))
  have hc (x : P.cochain.X (i+1)) : C.cochain.d (i+1) (D x) = 0 := by
    have h := hn (P.cochain.d (i+1) x)
    rw [P.cochain.dd,map_zero,add_zero] at h
    change C.cochain.d (i+1) (f.app (i+1) x - H (i+1) (P.cochain.d (i+1) x)) = 0
    rw [map_sub,f.comm,h,sub_self]
  let K := D.codRestrict (cycles C.cochain (i+1)) (fun x => LinearMap.mem_ker.mpr (hc x))
  letI : Module.Projective R (P.cochain.X (i+1)) := hP (i+1)
  obtain ⟨L,hL⟩ := Module.projective_lifting_property (nativeDIntoCycles31 C i) K
    (nativeDIntoCycles_surj31 C hC i)
  refine ⟨L,?_⟩
  intro x
  have h := congrArg Subtype.val (LinearMap.congr_fun hL x)
  change C.cochain.d i (L x) = f.app (i+1) x - H (i+1) (P.cochain.d (i+1) x) at h
  rw [h,sub_add_cancel]

private def nativeHomotopyUpdate31 (H : ∀ i, P.cochain.X (i+1) →ₗ[R] C.cochain.X i)
    (i : ℤ) (L : P.cochain.X (i+1) →ₗ[R] C.cochain.X i) (j : ℤ) :
    P.cochain.X (j+1) →ₗ[R] C.cochain.X j :=
  if h : i=j then cast (congrArg (fun m => P.cochain.X (m+1) →ₗ[R] C.cochain.X m) h) L else H j

private theorem nativeHomotopyUpdate_same31 (H : ∀ i, P.cochain.X (i+1) →ₗ[R] C.cochain.X i)
    (i : ℤ) (L : P.cochain.X (i+1) →ₗ[R] C.cochain.X i) : nativeHomotopyUpdate31 H i L i = L := by
  unfold nativeHomotopyUpdate31
  rw [dif_pos (rfl : i=i)]
  rfl

private theorem nativeHomotopyUpdate_other31 (H : ∀ i, P.cochain.X (i+1) →ₗ[R] C.cochain.X i)
    (i : ℤ) (L : P.cochain.X (i+1) →ₗ[R] C.cochain.X i) {j : ℤ} (h : i≠j) :
    nativeHomotopyUpdate31 H i L j = H j := by
  rw [nativeHomotopyUpdate31,dif_neg h]

theorem nativeChain_nullHomotopy_from_projective31 (f : Chain P.cochain C.cochain)
    (hP : NativeBoundedProjective31 P) (hC : Acyclic C.cochain) :
    ∃ H : ∀ i, P.cochain.X (i+1) →ₗ[R] C.cochain.X i,
      ∀ i x, f.app (i+1) x = C.cochain.d i (H i x) + H (i+1) (P.cochain.d (i+1) x) := by
  have down : ∀ m : ℕ, ∃ H : ∀ i, P.cochain.X (i+1) →ₗ[R] C.cochain.X i,
      ∀ i ≥ P.upper - (m:ℤ), ∀ x, f.app (i+1) x =
        C.cochain.d i (H i x) + H (i+1) (P.cochain.d (i+1) x) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ => 0, ?_⟩
      intro i hi x
      have hs := P.outside (i+1) (Or.inr (by omega))
      have hx : x = 0 := hs.elim x 0
      simp only [hx,map_zero,zero_add]
    | succ m prev =>
      obtain ⟨H,hH⟩ := prev
      let i₀ := P.upper - (↑(m+1) : ℤ)
      have hn : P.upper - (m:ℤ) ≤ i₀+1 := by dsimp only [i₀]; omega
      obtain ⟨L,hL⟩ := nativeProjectiveHomotopy_step31 f hP hC H i₀ (hH (i₀+1) hn)
      refine ⟨nativeHomotopyUpdate31 H i₀ L, ?_⟩
      intro j hj x
      by_cases e : j=i₀
      · subst j
        rw [nativeHomotopyUpdate_same31,nativeHomotopyUpdate_other31 H i₀ L (by omega)]
        exact hL x
      · have hpast : P.upper - (m:ℤ) ≤ j := by dsimp only [i₀] at e; omega
        rw [nativeHomotopyUpdate_other31 H i₀ L (Ne.symm e),
          nativeHomotopyUpdate_other31 H i₀ L (by dsimp only [i₀] at e ⊢; omega)]
        exact hH j hpast x
  let m := (P.upper-P.lower+1).toNat
  obtain ⟨H,hH⟩ := down m
  refine ⟨H, ?_⟩
  intro i x
  by_cases hi : P.upper - (m:ℤ) ≤ i
  · exact hH i hi x
  · have hl : i+1 < P.lower := by dsimp only [m] at hi; omega
    have hs := P.outside (i+1) (Or.inl hl)
    have hx : x = 0 := hs.elim x 0
    simp only [hx,map_zero,zero_add]

#print axioms nativeChain_nullHomotopy_from_projective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
