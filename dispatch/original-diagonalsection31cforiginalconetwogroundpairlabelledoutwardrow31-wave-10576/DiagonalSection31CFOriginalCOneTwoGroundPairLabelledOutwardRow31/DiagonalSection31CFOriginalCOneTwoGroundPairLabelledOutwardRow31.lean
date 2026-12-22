import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundCollarAngleOrientation31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoFactorChiRow31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCodimPhase31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoBoundaryRoster31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoAerialGapRange31
import HigherReconstruction.DiagonalSection31CFOriginalPrintPhaseInteriorSmooth31
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The bottom row on the ground-pair member of the original *six*
ordered faces. The edge is an actual Codim arc (no padded graph).
The interior orientation is that inherited from the ordered printed
first-aerial chart. Its outward-first determinant is positive here,
so the normalized row is not negated and the Jacobian of χ is
included exactly once. No equality with a supplied compact integral
and no Stokes identity is a premise or conclusion. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace

open FaceCensus

/-- Open faces of the same carrier, indexed by the original finite
label equivalence. Corners are left out here; no face orientation is
assigned by this membership definition. -/
def cf31COneTwoLabelledOpenFace31 (p : CFOriginalCompactBoundaryLabels31 0 2) :
    Set (cf31ARRTWOpenEllipsoidClosure31 0 2) :=
  match cf31OriginalCOneTwoBoundary_equiv31.symm p with
  | .groundPair => {w | cf31COneTwoParentD31 w.val = 0 ∧ 0 < cf31COneTwoParentH31 w.val}
  | .aerialGap i => {w | w ∈ cf31COneTwoAerialGapSource31 i ∧ cf31COneTwoParentH31 w.val = 0}
  | .aerialGround j => {w | cf31COneTwoActualTripleScale31 j w.val = 0 ∧
      0 < (cf31COneTwoTripleDirection31 j w.val).2}

private theorem cf31COneTwoGroundCollarFaceCoordinates31 (θ : ℝ) (h₀ : 0 < θ)
    (hπ : θ < Real.pi) :
    let w := cf31COneTwoGroundCollarAnglePoint31 0 θ le_rfl (by norm_num) ⟨h₀.le,hπ.le⟩
    cf31COneTwoParentD31 w.val = 0 ∧
      cf31COneTwoParentX31 w.val = Real.cos θ ∧
      cf31COneTwoParentH31 w.val = cf31COneTwoGroundCollarV31 θ := by
  intro w
  let q := cf31COneTwoGroundPairCollarRadius31 (0:ℝ)
  have hq : q = 1 := by norm_num [q,cf31COneTwoGroundPairCollarRadius31]
  have E := cf31COneTwoGroundCollarAnglePoint_read31 0 θ le_rfl (by norm_num)
    ⟨h₀.le,hπ.le⟩
  have eX : cf31COneTwoParentX31 w.val = q*Real.cos θ :=
    congrArg (fun t : CF31COneTwoGroundPairParentScalar31 => t.1) E
  have eH : cf31COneTwoParentH31 w.val = q*cf31COneTwoGroundCollarV31 θ :=
    congrArg (fun t : CF31COneTwoGroundPairParentScalar31 => t.2.1) E
  have eD : cf31COneTwoParentD31 w.val = 0 :=
    congrArg (fun t : CF31COneTwoGroundPairParentScalar31 => t.2.2) E
  rw [hq,one_mul] at eX eH
  exact ⟨eD,eX,eH⟩

theorem cf31COneTwoGroundCollarAngle_memOriginalGroundFace31
    (θ : ℝ) (h₀ : 0 < θ) (hπ : θ < Real.pi) :
    cf31COneTwoGroundCollarAnglePoint31 0 θ le_rfl (by norm_num) ⟨h₀.le,hπ.le⟩ ∈
      cf31COneTwoLabelledOpenFace31
        (cf31OriginalCOneTwoBoundary_equiv31 CF31OriginalCOneTwoFace.groundPair) := by
  unfold cf31COneTwoLabelledOpenFace31
  rw [Equiv.symm_apply_apply]
  obtain ⟨hD,_,hH⟩ := cf31COneTwoGroundCollarFaceCoordinates31 θ h₀ hπ
  exact ⟨hD,hH.symm ▸ cf31COneTwoGroundCollarV_pos31 θ h₀ hπ⟩

/-- A simple two-slot graph used only to read the old pair-direction
map. The companion slot goes to the other ordered ground point: a
constant-target double slot would not be a simple graph. The A.5
one-form is still evaluated on the original Codim arc below. -/
private def cf31COneTwoGroundCodimPhaseHelper31 (j : Fin 2) : Graph 0 2 where
  src := fun _ => 0
  dst := fun e =>
    match e with
    | .inl p => Fin.elim0 p.1
    | .inr i => if i=0 then .inr j else .inr (1-j)
  proper := by
    intro e
    cases e with
    | inl p => exact Fin.elim0 p.1
    | inr i =>
      intro h
      change (if i=0 then (Sum.inr j : Vertex 0 2) else Sum.inr (1-j)) =
        Sum.inl (0 : Fin 1) at h
      by_cases hi : i=0
      · rw [if_pos hi] at h
        exact Sum.noConfusion h
      · rw [if_neg hi] at h
        exact Sum.noConfusion h
  simple := by
    rintro (⟨i,_⟩ | i) (⟨k,_⟩ | k) h
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 k
    · have hd : (if i=0 then j else 1-j) = (if k=0 then j else 1-j) := by
        have h' := congrArg Prod.snd h
        have hdst (t : Fin 2) :
            (if t=0 then (Sum.inr j : Vertex 0 2) else Sum.inr (1-j)) =
              Sum.inr (if t=0 then j else 1-j) := by
          split <;> rfl
        change (if i=0 then (Sum.inr j : Vertex 0 2) else Sum.inr (1-j)) =
          (if k=0 then (Sum.inr j : Vertex 0 2) else Sum.inr (1-j)) at h'
        rw [hdst i,hdst k] at h'
        exact Sum.inr.inj h'
      have eq : i=k := by
        by_contra hn
        rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
        · have hk : k=1 := by omega
          subst k
          rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
          · exact (by decide : ¬ ((if (0:Fin 2)=0 then (0:Fin 2) else 1-0) =
              (if (1:Fin 2)=0 then (0:Fin 2) else 1-0))) hd
          · exact (by decide : ¬ ((if (0:Fin 2)=0 then (1:Fin 2) else 1-1) =
              (if (1:Fin 2)=0 then (1:Fin 2) else 1-1))) hd
        · have hk : k=0 := by omega
          subst k
          rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
          · exact (by decide : ¬ ((if (1:Fin 2)=0 then (0:Fin 2) else 1-0) =
              (if (0:Fin 2)=0 then (0:Fin 2) else 1-0))) hd
          · exact (by decide : ¬ ((if (1:Fin 2)=0 then (1:Fin 2) else 1-1) =
              (if (0:Fin 2)=0 then (1:Fin 2) else 1-1))) hd
      exact congrArg Sum.inr eq

private theorem cf31COneTwoGroundCodim_asExistingPhase31
    {G : Codim 0 2} (e : ↥G.arcs) (j : Fin 2) (he : e.val.2 = .inr j)
    (w : CF31ARRTWEllipsoidProduct31 0 2) :
    let F : Graph 0 2 :=
      cf31COneTwoGroundCodimPhaseHelper31 j
    cf31ARRTWOriginalCodimPhase31 e w = cf31ARRTWEdgePhase31 F (.inr 0) w := by
  intro F
  have hs : e.val.1 = (0:Fin (0+1)) := Fin.ext (by omega)
  have hp : cf31A5CodimDirectPair31 e = cf31DoublePhaseDirectPair F (.inr 0) := by
    apply Subtype.ext
    change ((.inl e.val.1 : CFDoubleLabels31 0 2), cf31A5CodimTargetLabel31 e) =
      (.inl (0:Fin 1),.inr (.inr j))
    rw [hs,cf31A5CodimTargetLabel31,he]
  have hq : cf31A5CodimReflectedPair31 e = cf31DoublePhaseReflectedPair F (.inr 0) := by
    apply Subtype.ext
    change ((.inr (.inl e.val.1) : CFDoubleLabels31 0 2), cf31A5CodimTargetLabel31 e) =
      (.inr (.inl (0:Fin 1)),.inr (.inr j))
    rw [hs,cf31A5CodimTargetLabel31,he]
  unfold cf31ARRTWOriginalCodimPhase31 cf31ARRTWEdgePhase31
  rw [hp,hq]

/-- The genuine target retained by this labelled face gives the exact
old one-edge factor. This equality is for the boundary phase itself,
not merely its degree or homotopy class. -/
theorem cf31COneTwoGroundCodimAnglePhase_read31
    {G : Codim 0 2} (e : ↥G.arcs) (j : Fin 2) (he : e.val.2 = .inr j)
    (θ : ℝ) (h₀ : 0 < θ) (hπ : θ < Real.pi) :
    let w := cf31COneTwoGroundCollarAnglePoint31 0 θ le_rfl (by norm_num) ⟨h₀.le,hπ.le⟩
    cf31ARRTWOriginalCodimPhase31 e w.val =
      cf31COneTwoFactorPhaseOnChi31 (cf31COneTwoGroundCollarChi31 θ) := by
  intro w
  obtain ⟨eD,eX,eH⟩ := cf31COneTwoGroundCollarFaceCoordinates31 θ h₀ hπ
  have hv : 0 < cf31COneTwoGroundCollarV31 θ := cf31COneTwoGroundCollarV_pos31 θ h₀ hπ
  let F : Graph 0 2 :=
    cf31COneTwoGroundCodimPhaseHelper31 j
  have h := cf31COneTwoGroundPair_sameFactorPhase31 F (.inr 0) j rfl w eD (eH.symm ▸ hv)
  change cf31ARRTWEdgePhase31 F (.inr 0) w.val =
    cf31COneTwoFactorPhaseOnChi31 (-(cf31COneTwoParentX31 w.val)/cf31COneTwoParentH31 w.val) at h
  rw [eX,eH] at h
  exact (cf31COneTwoGroundCodim_asExistingPhase31 e j he w.val).trans h

def cf31COneTwoGroundAnglePhase31 (θ : ℝ) : ℝ × ℝ :=
  cf31COneTwoFactorPhaseOnChi31 (cf31COneTwoGroundCollarChi31 θ)

private theorem cf31COneTwoGroundAngleFactorDifferentiable31 (χ : ℝ) :
    DifferentiableAt ℝ cf31COneTwoFactorPhaseOnChi31 χ := by
  let x := cf31COneTwoFactorChart31 χ
  let G := cf31COneTwoOneEdgeGraph31
  let e := cf31COneTwoFactorSlot31
  let f : ℝ → Chart ℝ 0 1 := fun t => fun _ => t
  have he : f χ = x.val := rfl
  have hf : Differentiable ℝ f := differentiable_pi.mpr (fun _ => differentiable_id)
  have hp : ContDiffAt ℝ ⊤ (fun y : Chart ℝ 0 1 => cf31PrintedEdgePhase G y e) x.val :=
    cf31PrintedEdgePhase_contDiffAt G x e
  have hp' : DifferentiableAt ℝ (fun y : Chart ℝ 0 1 => cf31PrintedEdgePhase G y e) (f χ) := by
    rw [he]
    exact hp.differentiableAt le_top
  have hh : DifferentiableAt ℝ
      ((fun y : Chart ℝ 0 1 => cf31PrintedEdgePhase G y e) ∘ f) χ :=
    hp'.comp χ (hf χ)
  exact hh

private theorem cf31COneTwoGroundAngleScalarChain31 (P : ℝ → ℝ) (θ χ t : ℝ)
    (hP : DifferentiableAt ℝ P χ)
    (hC : HasDerivAt cf31COneTwoGroundCollarChi31 t θ)
    (hχ : χ = cf31COneTwoGroundCollarChi31 θ) :
    deriv (fun u => P (cf31COneTwoGroundCollarChi31 u)) θ =
      deriv (fun u : ℝ => P (χ+u)) (0:ℝ) * t := by
  have hr : HasDerivAt (fun u : ℝ => χ+u) 1 (0:ℝ) := by
    simpa only [zero_add] using (hasDerivAt_const (0:ℝ) χ).fun_add (hasDerivAt_id' (0:ℝ))
  have hz : χ = (fun u : ℝ => χ+u) 0 := (add_zero χ).symm
  have hP₀ : HasDerivAt P (deriv P χ) χ := hP.hasDerivAt
  have hc₀ : HasDerivAt (P ∘ (fun u : ℝ => χ+u)) (deriv P χ * 1) (0:ℝ) :=
    HasDerivAt.comp_of_eq (h₂ := P) (h := fun u : ℝ => χ+u) (0:ℝ) hP₀ hr hz
  have e := hc₀.deriv
  change deriv (fun u : ℝ => P (χ+u)) 0 = deriv P χ * 1 at e
  rw [e,mul_one]
  have hcθ : HasDerivAt (P ∘ cf31COneTwoGroundCollarChi31) (deriv P χ * t) θ :=
    HasDerivAt.comp_of_eq (h₂ := P) (h := cf31COneTwoGroundCollarChi31) θ hP₀ hC hχ
  exact hcθ.deriv

/-- Signed collar-chart coefficient on the original groundPair row.
The outputs identify the original label, the outward-first sign and the normalized
form evaluated on increasing θ, not the sign of a determinant of a
forgetting map. The old factor density is inserted after the true
derivative of the retained phase, not assumed equal as a field. -/
theorem cf31COneTwoGroundPairLabelledOutwardRow31
    {G : Codim 0 2} (e : ↥G.arcs) (j : Fin 2) (he : e.val.2 = .inr j)
    (θ : ℝ) (h₀ : 0 < θ) (hπ : θ < Real.pi) :
    let p := cf31OriginalCOneTwoBoundary_equiv31 CF31OriginalCOneTwoFace.groundPair
    let w := cf31COneTwoGroundCollarAnglePoint31 0 θ le_rfl (by norm_num) ⟨h₀.le,hπ.le⟩
    let χ := cf31COneTwoGroundCollarChi31 θ
    let L := fderiv ℝ cf31COneTwoGroundCollarToPrinted31 ((0:ℝ),θ)
    w ∈ cf31COneTwoLabelledOpenFace31 p ∧
    (0 < (!![(L (-1,0)).1,(L (0,1)).1;(L (-1,0)).2,(L (0,1)).2] :
      Matrix (Fin 2) (Fin 2) ℝ).det) ∧
    cf31CircleForm (cf31ARRTWOriginalCodimPhase31 e w.val)
      (deriv (fun u => (cf31COneTwoGroundAnglePhase31 u).1) θ,
       deriv (fun u => (cf31COneTwoGroundAnglePhase31 u).2) θ) / (2*Real.pi) =
        cf31COneTwoGroundCollarRate31 θ *
          cf31COneTwoOneEdgeNormalized31 (cf31COneTwoFactorChart31 χ) := by
  intro p w χ L
  have hSign := cf31COneTwoGroundCollarToPrinted_outwardPos31 θ h₀ hπ
  refine ⟨cf31COneTwoGroundCollarAngle_memOriginalGroundFace31 θ h₀ hπ,hSign,?_⟩
  have hPhase : cf31ARRTWOriginalCodimPhase31 e w.val = cf31COneTwoFactorPhaseOnChi31 χ :=
    cf31COneTwoGroundCodimAnglePhase_read31 e j he θ h₀ hπ
  rw [hPhase]
  let P := cf31COneTwoFactorPhaseOnChi31
  let t := cf31COneTwoGroundCollarRate31 θ
  have hd : DifferentiableAt ℝ P χ := cf31COneTwoGroundAngleFactorDifferentiable31 χ
  have hC : HasDerivAt cf31COneTwoGroundCollarChi31 t θ :=
    cf31COneTwoGroundCollarChi_hasDerivAt31 θ (cf31COneTwoGroundCollarV_pos31 θ h₀ hπ)
  have d₁ : deriv (fun u => (cf31COneTwoGroundAnglePhase31 u).1) θ =
      (cf31COneTwoChiVelocity31 P χ).1 * t :=
    cf31COneTwoGroundAngleScalarChain31 (fun u => (P u).1) θ χ t hd.fst hC rfl
  have d₂ : deriv (fun u => (cf31COneTwoGroundAnglePhase31 u).2) θ =
      (cf31COneTwoChiVelocity31 P χ).2 * t :=
    cf31COneTwoGroundAngleScalarChain31 (fun u => (P u).2) θ χ t hd.snd hC rfl
  rw [d₁,d₂,← cf31COneTwoFactorPhaseOnChi_row31 χ]
  change cf31CircleForm (P χ)
    ((cf31COneTwoChiVelocity31 P χ).1*t,(cf31COneTwoChiVelocity31 P χ).2*t)/(2*Real.pi) =
      t*(cf31CircleForm (P χ) (cf31COneTwoChiVelocity31 P χ)/(2*Real.pi))
  unfold cf31CircleForm
  ring

#print axioms cf31COneTwoLabelledOpenFace31
#print axioms cf31COneTwoGroundCollarAngle_memOriginalGroundFace31
#print axioms cf31COneTwoGroundCodimAnglePhase_read31
#print axioms cf31COneTwoGroundPairLabelledOutwardRow31

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
end
