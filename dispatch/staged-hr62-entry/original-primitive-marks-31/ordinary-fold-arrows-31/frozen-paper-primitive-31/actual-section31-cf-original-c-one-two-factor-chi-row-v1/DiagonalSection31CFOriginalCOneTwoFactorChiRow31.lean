import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoSameFactorPhase31

/-! The exact tangent coefficient of the common old C⁺₁,₁ factor in
its original ground coordinate. It comes from the checked printed
circle pullback, the actual chart direction, and the one-edge matrix,
not an application of an oriented compactification theorem. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace

def cf31COneTwoFactorPhaseOnChi31 (χ : ℝ) : ℝ × ℝ :=
  cf31PrintedEdgePhase cf31COneTwoOneEdgeGraph31
    (cf31COneTwoFactorChart31 χ).val cf31COneTwoFactorSlot31

def cf31COneTwoChiVelocity31 (P : ℝ → ℝ × ℝ) (χ : ℝ) : ℝ × ℝ :=
  (deriv (fun t : ℝ => (P (χ+t)).1) (0:ℝ),
    deriv (fun t : ℝ => (P (χ+t)).2) (0:ℝ))

def cf31COneTwoChiRow31 (P : ℝ → ℝ × ℝ) (χ : ℝ) : ℝ :=
  cf31CircleForm (P χ) (cf31COneTwoChiVelocity31 P χ)/(2*Real.pi)

theorem cf31COneTwoFactorPhaseOnChi_row31 (χ : ℝ) :
    cf31COneTwoChiRow31 cf31COneTwoFactorPhaseOnChi31 χ =
      cf31COneTwoOneEdgeNormalized31 (cf31COneTwoFactorChart31 χ) := by
  let x := cf31COneTwoFactorChart31 χ
  let e : Slot 0 1 := cf31COneTwoFactorSlot31
  let G := cf31COneTwoOneEdgeGraph31
  let v : Chart ℝ 0 1 := Pi.single e (1:ℝ)
  have he (i : Slot 0 1) : i=e := by
    cases i with
    | inl a => exact Fin.elim0 a.1
    | inr j => exact congrArg Sum.inr (Subsingleton.elim j (0:Fin 1))
  have hline (t : ℝ) : x.val+t • v = (cf31COneTwoFactorChart31 (χ+t)).val := by
    funext i
    rw [he i]
    change χ+t*(Pi.single e (1:ℝ) : Chart ℝ 0 1) e = χ+t
    rw [Pi.single_eq_same,mul_one]
  have P (t : ℝ) : cf31PrintedEdgePhase G (x.val+t • v) e =
    cf31COneTwoFactorPhaseOnChi31 (χ+t) :=
    congrArg (fun y : Chart ℝ 0 1 => cf31PrintedEdgePhase G y e) (hline t)
  have h := cf31PrintedEdgePhase_circlePullback G x v e
  have hr₁ : (fun t : ℝ => (cf31PrintedEdgePhase G (x.val+t • v) e).1) =
    (fun t : ℝ => (cf31COneTwoFactorPhaseOnChi31 (χ+t)).1) :=
    funext fun t => congrArg Prod.fst (P t)
  have hr₂ : (fun t : ℝ => (cf31PrintedEdgePhase G (x.val+t • v) e).2) =
    (fun t : ℝ => (cf31COneTwoFactorPhaseOnChi31 (χ+t)).2) :=
    funext fun t => congrArg Prod.snd (P t)
  rw [hr₁,hr₂,printedCFAngleForm_eq31] at h
  have hcard : Fintype.card (Slot 0 1) = 1 :=
    (HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.dimension 0 1).trans rfl
  have hd : cf31COneTwoOneEdgeFactor31.density x =
      form x.val v (G.src e) (G.dst e) := by
    change (G.rows x.val : Matrix (Slot 0 1) (Slot 0 1) ℝ).det = _
    exact Matrix.det_eq_elem_of_card_eq_one hcard e
  change cf31CircleForm (cf31PrintedEdgePhase G x.val e)
    (cf31COneTwoChiVelocity31 cf31COneTwoFactorPhaseOnChi31 χ)/(2*Real.pi) =
      cf31COneTwoOneEdgeFactor31.density x/(2*Real.pi)
  rw [hd]
  exact congrArg (fun a : ℝ => a/(2*Real.pi)) h

#print axioms cf31COneTwoFactorPhaseOnChi_row31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
end
