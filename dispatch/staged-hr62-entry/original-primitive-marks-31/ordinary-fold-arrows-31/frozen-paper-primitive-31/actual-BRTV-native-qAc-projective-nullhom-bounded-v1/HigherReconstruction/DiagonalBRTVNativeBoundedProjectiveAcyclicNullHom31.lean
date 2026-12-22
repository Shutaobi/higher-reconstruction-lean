import HigherReconstruction.DiagonalBRTVNativeProjectiveCancelAcyclicTop31

/-! A bounded projective source has null-homotopic cycles into a
bounded acyclic target. Descend through the actual finite support:
subtract one real single-slot boundary at each step. No target-term
projectivity or fixed quotient inverse is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalEnriched (Acyclic)
universe u
variable {R : Type u} [CommRing R] {P A : BoundedCoh R}

private theorem nativeHomSlot_eq_zero_outside31 (f : Homogeneous P A 0) (i : ℤ)
    (hi : i < P.lower ∨ P.upper < i) : f i = 0 := by
  apply LinearMap.ext
  intro x
  calc
    f i x = f i 0 := congrArg (f i) (P.outside_zero i hi x)
    _ = 0 := map_zero _
    _ = (0 : P.cochain.X i →ₗ[R] A.cochain.X i) x := (LinearMap.zero_apply x).symm

theorem boundedAcyclic_projectiveSource_nullHom31
    (hA : Acyclic A.cochain) (hP : ∀ i, Module.Projective R (P.cochain.X i))
    (f : Homogeneous P A 0) (hf : delta 0 f = 0) :
    ∃ h : Homogeneous P A (-1), delta (-1) h = f := by
  have step : ∀ N : ℕ, ∀ g : Homogeneous P A 0,
      delta 0 g = 0 → (∀ i, P.lower + (N:ℤ) ≤ i → g i = 0) →
      ∃ h : Homogeneous P A (-1), delta (-1) h = g := by
    intro N
    induction N with
    | zero =>
        intro g _hg hb
        have hg₀ : g = 0 := by
          funext i
          change g i = 0
          by_cases hi : P.lower ≤ i
          · exact hb i (by simpa using hi)
          · exact nativeHomSlot_eq_zero_outside31 g i (Or.inl (lt_of_not_ge hi))
        exact ⟨0,(map_zero (differential (A:=P) (B:=A) (-1))).trans hg₀.symm⟩
    | succ N ih =>
        intro g hg hb
        let j := P.lower + (N:ℤ)
        have hn : g (j+1) = 0 := hb _ (by dsimp [j]; omega)
        obtain ⟨h,hj,ha⟩ := boundedAcyclic_oneSlotCancelTop31 hA j (hP j) g hg hn
        let g' : Homogeneous P A 0 := g - delta (-1) h
        have hz : delta 0 g' = 0 := by
          change (differential (A:=P) (B:=A) 0) (g - delta (-1) h) = 0
          rw [map_sub,show (differential (A:=P) (B:=A) 0) g = 0 from hg,
            show (differential (A:=P) (B:=A) 0) (delta (-1) h) = 0 from delta_square (-1) h,
            sub_zero]
        have hb' (i : ℤ) (hi : P.lower + (N:ℤ) ≤ i) : g' i = 0 := by
          change g i - delta (-1) h i = 0
          by_cases e : i = j
          · subst i
            exact sub_eq_zero.mpr hj.symm
          · have hi' : j < i := by dsimp [j] at *; omega
            rw [ha i hi', hb i (by dsimp [j] at hi'; omega), sub_zero]
        obtain ⟨v,hv⟩ := ih g' hz hb'
        refine ⟨v+h,?_⟩
        change (differential (A:=P) (B:=A) (-1)) (v+h) = g
        rw [map_add]
        change delta (-1) v + delta (-1) h = g
        rw [hv]
        exact sub_add_cancel _ _
  let N := (P.upper-P.lower+1).toNat
  have hN : P.upper < P.lower + (N:ℤ) := by dsimp [N]; omega
  exact step N f hf (fun i hi => nativeHomSlot_eq_zero_outside31 f i (Or.inr (lt_of_lt_of_le hN hi)))

#print axioms boundedAcyclic_projectiveSource_nullHom31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
