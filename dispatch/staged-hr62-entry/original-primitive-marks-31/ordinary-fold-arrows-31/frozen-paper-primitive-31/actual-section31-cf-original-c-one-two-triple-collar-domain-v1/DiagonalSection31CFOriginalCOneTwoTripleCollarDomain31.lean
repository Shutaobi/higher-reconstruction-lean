import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleCollarScalarRead31
import Mathlib.Topology.Neighborhoods
import Mathlib.Tactic.Linarith

/-! The exact relative open domain of the original invariant-triple
collar. The chosen side is separated from the other ground label by
|delta| < D, and the exact native quadratic has positive discriminant.
These open conditions include all points of this invariant triple
facet; they exclude the opposite triple and any ground-pair collision. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

abbrev CF31COneTwoCollarParameters31 := ℝ × (ℝ × ℝ)

def cf31COneTwoCollarQuadrant31 : Set CF31COneTwoCollarParameters31 :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.2 ∧ (2/3:ℝ)*p.2.1^2 + 2*p.2.2^2 = 1}

def cf31COneTwoCollarParameterOpen31 (j : Fin 2) : Set CF31COneTwoCollarParameters31 :=
  {p | 0 < cf31COneTwoCollarRadicand31 p.1 p.2.1 p.2.2 ∧
    |p.1*p.2.1| < cf31COneTwoCollarD31 j p.1 p.2.1 p.2.2}

theorem cf31COneTwoCollarParameterOpen_isOpen31 (j : Fin 2) :
    IsOpen (cf31COneTwoCollarParameterOpen31 j) := by
  have hD : Continuous (fun p : CF31COneTwoCollarParameters31 =>
      cf31COneTwoCollarD31 j p.1 p.2.1 p.2.2) :=
    (cf31COneTwoCollarValue_continuous31 j).snd.snd.fst
  have hr : Continuous (fun p : CF31COneTwoCollarParameters31 => p.1) := continuous_fst
  have hu : Continuous (fun p : CF31COneTwoCollarParameters31 => p.2.1) := continuous_snd.fst
  exact (isOpen_lt continuous_const cf31COneTwoCollarRadicand_continuous31).inter
    (isOpen_lt ((hr.mul hu).abs) hD)

/-- Test on the same scalar ambient into which the compact chamber is
read, before choosing the radius and child direction as coordinates. -/
def cf31COneTwoCollarScalarOpen31 (j : Fin 2) : Set CF31COneTwoCollarScalar31 :=
  {z | let δ := cf31COneTwoParentDelta31 j z.1 z.2.2.1
       0 < cf31COneTwoRadialRadicand31 δ z.2.1 ∧ |δ| < z.2.2.1}

theorem cf31COneTwoCollarScalarOpen_isOpen31 (j : Fin 2) :
    IsOpen (cf31COneTwoCollarScalarOpen31 j) := by
  let C := CF31COneTwoCollarScalar31
  have hx : Continuous (fun z : C => z.1) := continuous_fst
  have hH : Continuous (fun z : C => z.2.1) := continuous_snd.fst
  have hD : Continuous (fun z : C => z.2.2.1) := continuous_snd.snd.fst
  have hd : Continuous (fun z : C => cf31COneTwoParentDelta31 j z.1 z.2.2.1) :=
    hx.sub ((continuous_const.mul hD).div_const 2)
  have hQ : Continuous (fun z : C =>
      cf31COneTwoRadialRadicand31 (cf31COneTwoParentDelta31 j z.1 z.2.2.1) z.2.1) := by
    unfold cf31COneTwoRadialRadicand31
    exact (continuous_const.sub (continuous_const.mul (hd.pow 2))).sub
      (continuous_const.mul (hH.pow 2))
  exact (isOpen_lt continuous_const hQ).inter (isOpen_lt hd.abs hD)

def cf31COneTwoTripleChartSource31 (j : Fin 2) : Set (cf31ARRTWOpenEllipsoidClosure31 0 2) :=
  cf31COneTwoNativeCollarRead31 j ⁻¹' cf31COneTwoCollarScalarOpen31 j

theorem cf31COneTwoTripleChartSource_isOpen31 (j : Fin 2) :
    IsOpen (cf31COneTwoTripleChartSource31 j) :=
  (cf31COneTwoCollarScalarOpen_isOpen31 j).preimage (cf31COneTwoNativeCollarRead_continuous31 j)

def cf31COneTwoTripleChartRead31 (j : Fin 2) (w : cf31ARRTWOpenEllipsoidClosure31 0 2) :
    CF31COneTwoCollarParameters31 :=
  (cf31COneTwoActualTripleScale31 j w.val,cf31COneTwoTripleDirection31 j w.val)

theorem cf31COneTwoTripleChartRead_continuous31 (j : Fin 2) :
    Continuous (cf31COneTwoTripleChartRead31 j) := by
  have f := cf31COneTwoNativeCollarRead_continuous31 j
  exact f.snd.snd.snd.snd.prodMk f.snd.snd.snd.fst

private theorem cf31COneTwoGroundSide_abs31 (j : Fin 2) : |cf31COneTwoGroundSide31 j| = 1 := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · norm_num [cf31COneTwoGroundSide31]
  · norm_num [cf31COneTwoGroundSide31]

theorem cf31COneTwoTripleChart_nativeRead31 (j : Fin 2)
    (w : cf31ARRTWOpenEllipsoidClosure31 0 2) (hw : w ∈ cf31COneTwoTripleChartSource31 j) :
    cf31COneTwoTripleChartRead31 j w ∈
      cf31COneTwoCollarQuadrant31 ∩ cf31COneTwoCollarParameterOpen31 j ∧
    cf31COneTwoNativeCollarRead31 j w = cf31COneTwoCollarValue31 j (cf31COneTwoTripleChartRead31 j w) := by
  let s := cf31COneTwoGroundSide31 j
  let X := cf31COneTwoParentX31 w.val
  let H := cf31COneTwoParentH31 w.val
  let D := cf31COneTwoParentD31 w.val
  let δ := cf31COneTwoParentDelta31 j X D
  let r := cf31COneTwoActualTripleScale31 j w.val
  let p := cf31COneTwoTripleDirection31 j w.val
  have hs : s^2 = 1 := cf31COneTwoGroundSide_square31 j
  have ex : X = δ+s*D/2 := by
    change X = (X-s*D/2)+s*D/2
    exact (sub_add_cancel _ _).symm
  have hS : X^2+2*H^2+D^2/2 = 1 := (cf31COneTwoParent_spherical31 w.val w.property).2.2
  have hS' : (δ+s*D/2)^2+2*H^2+D^2/2 = 1 := by
    rw [← ex]
    exact hS
  change 0 < cf31COneTwoRadialRadicand31 δ H ∧ |δ| < D at hw
  have hD : 0 < D := lt_of_le_of_lt (abs_nonneg _) hw.2
  have hl := neg_abs_le (s*δ)
  rw [abs_mul,show |s| = 1 from cf31COneTwoGroundSide_abs31 j,one_mul] at hl
  have hb : 0 ≤ s*δ+(3/2:ℝ)*D := by linarith only [hl,hw.2,hD]
  obtain ⟨ed,eH,er⟩ := cf31COneTwoActualTripleScale_read31 j w.val w.property
  change δ = r*p.1 at ed
  change H = r*p.2 at eH
  change r = cf31COneTwoTripleRadius31 δ H at er
  have hr : 0 ≤ r := by
    rw [er]
    exact Real.sqrt_nonneg _
  have ev : 0 ≤ p.2 := cf31COneTwoTripleDirection_height_nonneg31 j w.val w.property
  have em : (2/3:ℝ)*p.1^2+2*p.2^2 = 1 := cf31COneTwoTripleDirection_moment31 j w.val w.property
  have eD : D = cf31COneTwoCollarD31 j r p.1 p.2 := by
    have e := cf31COneTwoRadialRoot_read31 s δ H D hs hS' hb
    rw [ed,eH] at e
    exact e
  have eX : X = cf31COneTwoCollarX31 j r p.1 p.2 := by
    calc
      X = δ+s*D/2 := ex
      _ = _ := by
        change δ+s*D/2 = r*p.1+s*cf31COneTwoCollarD31 j r p.1 p.2/2
        rw [ed,eD]
  have hstrict : 0 < cf31COneTwoCollarRadicand31 r p.1 p.2 ∧
      |r*p.1| < cf31COneTwoCollarD31 j r p.1 p.2 := by
    obtain ⟨hq,hd⟩ := hw
    rw [ed,eH] at hq
    rw [ed,eD] at hd
    exact ⟨hq,hd⟩
  refine ⟨⟨⟨hr,ev,em⟩,hstrict⟩,?_⟩
  change (X,H,D,p,r) = (cf31COneTwoCollarX31 j r p.1 p.2,r*p.2,
    cf31COneTwoCollarD31 j r p.1 p.2,(p.1,p.2),r)
  exact Prod.ext eX (Prod.ext eH (Prod.ext eD (Prod.ext rfl rfl)))

theorem cf31COneTwoCollarValue_memScalarOpen31 (j : Fin 2) (p : CF31COneTwoCollarParameters31)
    (hp : p ∈ cf31COneTwoCollarParameterOpen31 j) :
    cf31COneTwoCollarValue31 j p ∈ cf31COneTwoCollarScalarOpen31 j := by
  let r := p.1
  let u := p.2.1
  let v := p.2.2
  let D := cf31COneTwoCollarD31 j r u v
  have eδ : cf31COneTwoParentDelta31 j (cf31COneTwoCollarX31 j r u v) D = r*u := by
    change r*u+cf31COneTwoGroundSide31 j*D/2-cf31COneTwoGroundSide31 j*D/2 = r*u
    exact add_sub_cancel_right _ _
  change 0 < cf31COneTwoRadialRadicand31
      (cf31COneTwoParentDelta31 j (cf31COneTwoCollarX31 j r u v) D) (r*v) ∧
    |cf31COneTwoParentDelta31 j (cf31COneTwoCollarX31 j r u v) D| < D
  rw [eδ]
  exact hp

#print axioms cf31COneTwoCollarParameterOpen_isOpen31
#print axioms cf31COneTwoCollarScalarOpen_isOpen31
#print axioms cf31COneTwoTripleChartSource_isOpen31
#print axioms cf31COneTwoTripleChartRead_continuous31
#print axioms cf31COneTwoTripleChart_nativeRead31
#print axioms cf31COneTwoCollarValue_memScalarOpen31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
