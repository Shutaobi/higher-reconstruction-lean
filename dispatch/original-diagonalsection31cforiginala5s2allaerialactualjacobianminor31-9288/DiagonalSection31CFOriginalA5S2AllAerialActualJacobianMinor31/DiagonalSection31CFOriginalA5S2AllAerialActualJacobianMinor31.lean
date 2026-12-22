import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientFullFDeriv31

/-! Matrix entries of the *actual* normalized original all-aerial
S₂ derivative, with the outward-normal cofactor ordering in view.
Column zero is the positive inward scale direction; subsequent
columns are ascending original inner coordinates. Rows are the
published ascending parent chart coordinates. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)

abbrev CF31A5AllAerialInnerDim31 := 2*b+F.grounds.card

theorem cf31A5AllAerialJacobian_dim31 (hTwo : m-F.grounds.card+1 = 2) :
    CF31A5AllAerialInnerDim31 F + 1 = 2*b+m := by
  have hb := F.prefix_bound
  unfold CF31A5AllAerialInnerDim31
  omega

def cf31A5AllAerialJacobianRows31 (hTwo : m-F.grounds.card+1 = 2) :
    Fin (CF31A5AllAerialInnerDim31 F + 1) ≃ Slot b m :=
  (Fin.castOrderIso (cf31A5AllAerialJacobian_dim31 F hTwo)).toEquiv.trans
    (cf31OrderedSlotEquiv b m).symm

def cf31A5AllAerialJacobianOutside31 (hTwo : m-F.grounds.card+1 = 2)
    (j : {j : Fin m // j ∉ F.grounds}) : Fin (CF31A5AllAerialInnerDim31 F + 1) :=
  (cf31A5AllAerialJacobianRows31 F hTwo).symm (.inr j.val)

theorem cf31A5AllAerialJacobianOutside_val31 (hTwo : m-F.grounds.card+1 = 2)
    (j : {j : Fin m // j ∉ F.grounds}) :
    (cf31A5AllAerialJacobianOutside31 F hTwo j).val = 2*b+j.val.val :=
  cf31OrderedSlotEquiv_position b m (.inr j.val)

theorem cf31A5AllAerialJacobianRows_succAbove31 (hAll : F.aerials = Finset.univ)
    (hTwo : m-F.grounds.card+1 = 2) (j : {j : Fin m // j ∉ F.grounds})
    (i : Fin (CF31A5AllAerialInnerDim31 F)) :
    cf31A5AllAerialJacobianRows31 F hTwo ((cf31A5AllAerialJacobianOutside31 F hTwo j).succAbove i) =
      cf31A5AllAerialRetainedSlot31 F hAll ((cf31OrderedSlotEquiv b F.grounds.card).symm i) := by
  let D := cf31A5AllAerialJacobianRows31 F hTwo
  let E := cf31OrderedSlotEquiv b F.grounds.card
  let t := E.symm i
  apply D.symm.injective
  rw [D.symm_apply_apply]
  have e := cf31A5AllAerialRetainedSlot_succAbove31 F hAll hTwo j t
  change D.symm (cf31A5AllAerialRetainedSlot31 F hAll t) =
    (cf31A5AllAerialJacobianOutside31 F hTwo j).succAbove (E t) at e
  rw [show E t = i from E.apply_symm_apply i] at e
  exact e.symm

private theorem cf31A5AllAerialAmbientSlot_injective31 (hAll : F.aerials = Finset.univ) :
    Function.Injective (cf31A5AllAerialAmbientSlot31 F hAll) := by
  intro p q e
  rcases p with ⟨i,u⟩ | i <;> rcases q with ⟨j,v⟩ | j
  ·
    change (.inl (Fin.cast _ i,u) : Slot (F.aerials.card-1) F.grounds.card) =
      .inl (Fin.cast _ j,v) at e
    have e' := Sum.inl.inj e
    have h₁ : i = j := Fin.ext (congrArg (fun p : Fin (F.aerials.card-1) × Bool => p.1.val) e')
    have h₂ : u = v := congrArg Prod.snd e'
    exact congrArg Sum.inl (Prod.ext h₁ h₂)
  · cases e
  · cases e
  · exact congrArg Sum.inr (Sum.inr.inj e)

def cf31A5AllAerialJacobianColumns31 (hAll : F.aerials = Finset.univ) :
    Fin (CF31A5AllAerialInnerDim31 F+1) → CF31A5PositiveAmbient31 F :=
  Fin.cases (0,1) fun i =>
    (Pi.single (cf31A5AllAerialAmbientSlot31 F hAll
      ((cf31OrderedSlotEquiv b F.grounds.card).symm i)) 1,0)

def cf31A5AllAerialActualJacobian31 (h : F.Clean) (ha : 0 < F.aerials.card)
    (hAll : F.aerials = Finset.univ) (hTwo : m-F.grounds.card+1 = 2)
    (y : (cfRealNearOuter31 F h).X (K:=ℝ)) (z : cf31A5PositiveAmbientBasic31 F) :
    Matrix (Fin (CF31A5AllAerialInnerDim31 F+1)) (Fin (CF31A5AllAerialInnerDim31 F+1)) ℝ :=
  Matrix.of fun i k =>
    (fderiv ℝ (cf31A5ActualPositiveAmbientPrinted31 F h ha y) z.val
      (cf31A5AllAerialJacobianColumns31 F hAll k)) (cf31A5AllAerialJacobianRows31 F hTwo i)

variable (h : F.Clean) (ha : 0 < F.aerials.card)
    (hAll : F.aerials = Finset.univ) (hTwo : m-F.grounds.card+1 = 2)
    (j : {j : Fin m // j ∉ F.grounds}) (y : (cfRealNearOuter31 F h).X (K:=ℝ))
    (z : cf31A5PositiveAmbientBasic31 F)
    (hz : cf31A5ActualPositiveAdmissible31 F h (cf31A5PositiveAmbientInput31 F h ha y z))

include j hz in
private theorem cf31A5AllAerialActualJacobian_eval31
    (i k : Fin (CF31A5AllAerialInnerDim31 F+1)) :
    cf31A5AllAerialActualJacobian31 F h ha hAll hTwo y z i k =
      cf31A5AllAerialDerivativeRows31 F hAll z.val.2 (cf31A5AllAerialJacobianRows31 F hTwo i)
        (cf31A5AllAerialJacobianColumns31 F hAll k) := by
  unfold cf31A5AllAerialActualJacobian31
  rw [Matrix.of_apply,
    (cf31A5ActualPositiveAmbientPrinted_hasFDerivAt31 F h ha hAll hTwo j y z hz).fderiv]
  rfl

include hz in
theorem cf31A5AllAerialActualJacobian_normalPivot31 :
    cf31A5AllAerialActualJacobian31 F h ha hAll hTwo y z
      (cf31A5AllAerialJacobianOutside31 F hTwo j) 0 =
        -((-1 : ℝ)^F.before) / (z.val.2^2) := by
  rw [cf31A5AllAerialActualJacobian_eval31 F h ha hAll hTwo j y z hz]
  rw [show cf31A5AllAerialJacobianRows31 F hTwo (cf31A5AllAerialJacobianOutside31 F hTwo j) = .inr j.val
    from (cf31A5AllAerialJacobianRows31 F hTwo).apply_symm_apply _]
  rw [cf31A5AllAerialDerivativeRows_outside31 F hAll z.val.2 j]
  change (1 : ℝ)*(-((-1 : ℝ)^F.before) / (z.val.2^2)) =
    -((-1 : ℝ)^F.before) / (z.val.2^2)
  exact one_mul _

include hz in
theorem cf31A5AllAerialActualJacobian_normalOffPivot31
    (i : Fin (CF31A5AllAerialInnerDim31 F+1))
    (hi : i ≠ cf31A5AllAerialJacobianOutside31 F hTwo j) :
    cf31A5AllAerialActualJacobian31 F h ha hAll hTwo y z i 0 = 0 := by
  let D := cf31A5AllAerialJacobianRows31 F hTwo
  have he : D i ≠ .inr j.val := by
    intro e
    apply hi
    exact D.injective (e.trans (D.apply_symm_apply _).symm)
  obtain ⟨t,ht⟩ := (cf31A5AllAerialRetainedSlot_orOutside31 F hAll hTwo j (D i)).resolve_left he
  rw [cf31A5AllAerialActualJacobian_eval31 F h ha hAll hTwo j y z hz]
  change cf31A5AllAerialDerivativeRows31 F hAll z.val.2 (D i)
    (cf31A5AllAerialJacobianColumns31 F hAll 0) = 0
  rw [← ht, cf31A5AllAerialDerivativeRows_retained31 F hAll hTwo j z.val.2 t]
  rfl

include hz in
theorem cf31A5AllAerialActualJacobian_minor31 :
    (cf31A5AllAerialActualJacobian31 F h ha hAll hTwo y z).submatrix
      (cf31A5AllAerialJacobianOutside31 F hTwo j).succAbove (0 : Fin (CF31A5AllAerialInnerDim31 F+1)).succAbove =
        (1 : Matrix (Fin (CF31A5AllAerialInnerDim31 F)) (Fin (CF31A5AllAerialInnerDim31 F)) ℝ) := by
  ext i k
  rw [Matrix.submatrix_apply,Fin.succAbove_zero,cf31A5AllAerialActualJacobian_eval31 F h ha hAll hTwo j y z hz,
    cf31A5AllAerialJacobianRows_succAbove31 F hAll hTwo j,
    cf31A5AllAerialDerivativeRows_retained31 F hAll hTwo j]
  let E := cf31OrderedSlotEquiv b F.grounds.card
  let f : Fin (CF31A5AllAerialInnerDim31 F) → Slot (F.aerials.card-1) F.grounds.card :=
    fun i => cf31A5AllAerialAmbientSlot31 F hAll (E.symm i)
  have hinj : Function.Injective f :=
    (cf31A5AllAerialAmbientSlot_injective31 F hAll).comp E.symm.injective
  change (Pi.single (M := fun _ : Slot (F.aerials.card-1) F.grounds.card => ℝ) (f k) 1) (f i) = _
  rw [Matrix.one_apply]
  by_cases e : i = k
  · subst k
    rw [if_pos rfl]
    exact Pi.single_eq_same (M := fun _ : Slot (F.aerials.card-1) F.grounds.card => ℝ) (f i) 1
  · have hne : f i ≠ f k := fun p => e (hinj p)
    rw [if_neg e]
    exact Pi.single_eq_of_ne (M := fun _ : Slot (F.aerials.card-1) F.grounds.card => ℝ) hne 1

#print axioms cf31A5AllAerialJacobianOutside_val31
#print axioms cf31A5AllAerialJacobianRows_succAbove31
#print axioms cf31A5AllAerialActualJacobian_normalPivot31
#print axioms cf31A5AllAerialActualJacobian_normalOffPivot31
#print axioms cf31A5AllAerialActualJacobian_minor31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
