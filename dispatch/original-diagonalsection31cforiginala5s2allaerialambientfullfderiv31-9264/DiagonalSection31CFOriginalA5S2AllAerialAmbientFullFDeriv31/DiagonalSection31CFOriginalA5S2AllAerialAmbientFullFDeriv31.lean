import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientDerivative31

/-! The full Fréchet derivative of the actual normalized all-aerial
S₂ collar, assembled in its original finite coordinate product.
The unique outside position and every retained row are read from
the same original labels. Component derivatives are the proved
positive ambient derivatives, not an assumed matrix. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)

theorem cf31A5AllAerialRetainedSlot_injective31 (hAll : F.aerials = Finset.univ)
    (hTwo : m-F.grounds.card+1 = 2) (j : {j : Fin m // j ∉ F.grounds}) :
    Function.Injective (cf31A5AllAerialRetainedSlot31 F hAll) := by
  intro s t e
  have d : 2*b+F.grounds.card+1 = 2*b+m := by
    have hb := F.prefix_bound
    omega
  let p : Fin (2*b+F.grounds.card+1) :=
    Fin.cast d.symm (cf31OrderedSlotEquiv b m (.inr j.val))
  let E := cf31OrderedSlotEquiv b F.grounds.card
  have sE : Fin.cast d.symm (cf31OrderedSlotEquiv b m (cf31A5AllAerialRetainedSlot31 F hAll s)) =
      p.succAbove (E s) := cf31A5AllAerialRetainedSlot_succAbove31 F hAll hTwo j s
  have tE : Fin.cast d.symm (cf31OrderedSlotEquiv b m (cf31A5AllAerialRetainedSlot31 F hAll t)) =
      p.succAbove (E t) := cf31A5AllAerialRetainedSlot_succAbove31 F hAll hTwo j t
  apply E.injective
  apply Fin.succAbove_right_injective (p := p)
  exact sE.symm.trans ((congrArg (fun u => Fin.cast d.symm (cf31OrderedSlotEquiv b m u)) e).trans tE)

theorem cf31A5AllAerialRetainedSlot_notOutside31 (hAll : F.aerials = Finset.univ)
    (j : {j : Fin m // j ∉ F.grounds}) (t : Slot b F.grounds.card) :
    cf31A5AllAerialRetainedSlot31 F hAll t ≠ .inr j.val := by
  intro e
  rcases t with ⟨i,v⟩ | i
  · unfold cf31A5AllAerialRetainedSlot31 at e
    cases e
  · change (.inr ((cfActualRealFaceLabels31 F).ig i).val : Slot b m) = .inr j.val at e
    have h := Sum.inr.inj e
    exact j.property (h ▸ ((cfActualRealFaceLabels31 F).ig i).property)

theorem cf31A5AllAerialRetainedSlot_orOutside31 (hAll : F.aerials = Finset.univ)
    (hTwo : m-F.grounds.card+1 = 2) (j : {j : Fin m // j ∉ F.grounds})
    (u : Slot b m) : u = .inr j.val ∨ ∃ t : Slot b F.grounds.card,
      cf31A5AllAerialRetainedSlot31 F hAll t = u := by
  classical
  by_cases hu : u = .inr j.val
  · exact Or.inl hu
  · right
    have d : 2*b+F.grounds.card+1 = 2*b+m := by
      have hb := F.prefix_bound
      omega
    let p : Fin (2*b+F.grounds.card+1) :=
      Fin.cast d.symm (cf31OrderedSlotEquiv b m (.inr j.val))
    let q : Fin (2*b+F.grounds.card+1) :=
      Fin.cast d.symm (cf31OrderedSlotEquiv b m u)
    have ne : q ≠ p := by
      intro e
      exact hu ((cf31OrderedSlotEquiv b m).injective ((Fin.castOrderIso d.symm).injective e))
    obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq ne
    let E := cf31OrderedSlotEquiv b F.grounds.card
    let t := E.symm a
    refine ⟨t, (cf31OrderedSlotEquiv b m).injective ((Fin.castOrderIso d.symm).injective ?_)⟩
    have Et : Fin.cast d.symm (cf31OrderedSlotEquiv b m (cf31A5AllAerialRetainedSlot31 F hAll t)) =
        p.succAbove (E t) := cf31A5AllAerialRetainedSlot_succAbove31 F hAll hTwo j t
    exact Et.trans ((congrArg p.succAbove (E.apply_symm_apply a)).trans ha)

def cf31A5AllAerialDerivativeRows31 (hAll : F.aerials = Finset.univ) (ρ : ℝ)
    (u : Slot b m) : CF31A5PositiveAmbient31 F →L[ℝ] ℝ :=
  if ht : ∃ t : Slot b F.grounds.card, cf31A5AllAerialRetainedSlot31 F hAll t = u
  then cf31A5ActualRetainedProjection31 F hAll (Classical.choose ht)
  else cf31A5ActualOutsideNormalProjection31 F ρ

theorem cf31A5AllAerialDerivativeRows_retained31 (hAll : F.aerials = Finset.univ)
    (hTwo : m-F.grounds.card+1 = 2) (j : {j : Fin m // j ∉ F.grounds})
    (ρ : ℝ) (t : Slot b F.grounds.card) :
    cf31A5AllAerialDerivativeRows31 F hAll ρ (cf31A5AllAerialRetainedSlot31 F hAll t) =
      cf31A5ActualRetainedProjection31 F hAll t := by
  have ht : ∃ s : Slot b F.grounds.card,
      cf31A5AllAerialRetainedSlot31 F hAll s = cf31A5AllAerialRetainedSlot31 F hAll t := ⟨t,rfl⟩
  have e : Classical.choose ht = t := cf31A5AllAerialRetainedSlot_injective31 F hAll hTwo j
    (Classical.choose_spec ht)
  unfold cf31A5AllAerialDerivativeRows31
  rw [dif_pos ht,e]

theorem cf31A5AllAerialDerivativeRows_outside31 (hAll : F.aerials = Finset.univ)
    (ρ : ℝ) (j : {j : Fin m // j ∉ F.grounds}) :
    cf31A5AllAerialDerivativeRows31 F hAll ρ (.inr j.val) =
      cf31A5ActualOutsideNormalProjection31 F ρ := by
  have ht : ¬∃ t : Slot b F.grounds.card,
      cf31A5AllAerialRetainedSlot31 F hAll t = .inr j.val := by
    rintro ⟨t,e⟩
    exact cf31A5AllAerialRetainedSlot_notOutside31 F hAll j t e
  unfold cf31A5AllAerialDerivativeRows31
  rw [dif_neg ht]

def cf31A5AllAerialAmbientFDeriv31 (hAll : F.aerials = Finset.univ) (ρ : ℝ) :
    CF31A5PositiveAmbient31 F →L[ℝ] Chart ℝ b m :=
  ContinuousLinearMap.pi (cf31A5AllAerialDerivativeRows31 F hAll ρ)

theorem cf31A5ActualPositiveAmbientPrinted_hasFDerivAt31 (h : F.Clean)
    (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)
    (hTwo : m-F.grounds.card+1 = 2) (j : {j : Fin m // j ∉ F.grounds})
    (y : (cfRealNearOuter31 F h).X (K:=ℝ)) (z : cf31A5PositiveAmbientBasic31 F)
    (hz : cf31A5ActualPositiveAdmissible31 F h (cf31A5PositiveAmbientInput31 F h ha y z)) :
    HasFDerivAt (cf31A5ActualPositiveAmbientPrinted31 F h ha y)
      (cf31A5AllAerialAmbientFDeriv31 F hAll z.val.2) z.val := by
  unfold cf31A5AllAerialAmbientFDeriv31
  apply hasFDerivAt_pi.mpr
  intro u
  rcases cf31A5AllAerialRetainedSlot_orOutside31 F hAll hTwo j u with e | ⟨t,e⟩
  · rw [e, cf31A5AllAerialDerivativeRows_outside31 F hAll z.val.2 j]
    exact cf31A5ActualPositiveAmbientPrinted_outside_hasFDerivAt31 F h ha hAll y z hz j
  · rw [← e, cf31A5AllAerialDerivativeRows_retained31 F hAll hTwo j z.val.2 t]
    exact cf31A5ActualPositiveAmbientPrinted_retained_hasFDerivAt31 F h ha hAll y z hz t

#print axioms cf31A5AllAerialRetainedSlot_injective31
#print axioms cf31A5AllAerialRetainedSlot_notOutside31
#print axioms cf31A5AllAerialRetainedSlot_orOutside31
#print axioms cf31A5AllAerialDerivativeRows_retained31
#print axioms cf31A5AllAerialDerivativeRows_outside31
#print axioms cf31A5ActualPositiveAmbientPrinted_hasFDerivAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
