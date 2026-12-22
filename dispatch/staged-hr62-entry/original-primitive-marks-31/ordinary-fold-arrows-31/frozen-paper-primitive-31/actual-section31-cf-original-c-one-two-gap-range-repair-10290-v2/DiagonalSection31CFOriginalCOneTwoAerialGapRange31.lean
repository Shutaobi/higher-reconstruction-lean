import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairParentRange31
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Neighborhoods
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The three native aerial-only gap charts of the original
one-aerial/two-ground closure. The ground gauge keeps ordered ground
sites 0 and 1; the inserted *real* site is a. Its nonnegative height
b is the collar parameter. No additional choice of boundary direction
or ground-order relabeling is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoAerialGapInterval31 : Fin 3 → Set ℝ
  | 0 => Set.Iio 0
  | 1 => Set.Ioo 0 1
  | 2 => Set.Ioi 1

theorem cf31COneTwoAerialGapInterval_isOpen31 (i : Fin 3) :
    IsOpen (cf31COneTwoAerialGapInterval31 i) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
  · exact isOpen_Iio
  · exact isOpen_Ioo
  · exact isOpen_Ioi

theorem cf31COneTwoAerialGapInterval_iff31 (i : Fin 3) (a : ℝ) :
    a ∈ cf31COneTwoAerialGapInterval31 i ↔
      ∀ j : Fin 2, if j.val < i.val then (j.val:ℝ) < a else a < (j.val:ℝ) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
  · have l (j : Fin 2) : ¬ j.val < (0:Fin 3).val := by omega
    simp only [l,if_false]
    change a < 0 ↔ ∀ j : Fin 2, a < (j.val:ℝ)
    constructor
    · intro h j
      exact lt_of_lt_of_le h (Nat.cast_nonneg _)
    · intro h
      have e : ((0:Fin 2).val : ℝ)=0 := by norm_num
      have h0 := h 0
      rwa [e] at h0
  · change (0 < a ∧ a < 1) ↔ ∀ j : Fin 2, if j.val < (1:Fin 3).val then (j.val:ℝ) < a else a < (j.val:ℝ)
    have e₀ : (0:Fin 2).val < (1:Fin 3).val := by decide
    have e₁ : ¬ (1:Fin 2).val < (1:Fin 3).val := by decide
    have c₀ : ((0:Fin 2).val:ℝ)=0 := by norm_num
    have c₁ : ((1:Fin 2).val:ℝ)=1 := by norm_num
    constructor
    · rintro ⟨h₀,h₁⟩ j
      rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
      · rwa [if_pos e₀,c₀]
      · rwa [if_neg e₁,c₁]
    · intro h
      exact ⟨by simpa only [e₀,if_true,c₀] using h 0, by simpa only [e₁,if_false,c₁] using h 1⟩
  · have l (j : Fin 2) : j.val < (2:Fin 3).val := by omega
    simp only [l,if_true]
    change 1 < a ↔ ∀ j : Fin 2, (j.val:ℝ) < a
    constructor
    · intro h j
      have e : (j.val:ℝ) ≤ 1 := by exact_mod_cast (show j.val ≤ 1 by omega)
      exact lt_of_le_of_lt e h
    · intro h
      have e : ((1:Fin 2).val : ℝ)=1 := by norm_num
      have h1 := h 1
      rwa [e] at h1

theorem cf31COneTwoAerialGapInterval_noncollision31 {i : Fin 3} {a : ℝ}
    (ha : a ∈ cf31COneTwoAerialGapInterval31 i) (j : Fin 2) : a ≠ (j.val:ℝ) := by
  have h := (cf31COneTwoAerialGapInterval_iff31 i a).mp ha j
  split at h
  · exact ne_of_gt h
  · exact ne_of_lt h

/-- Positive centered parent normalization with fixed ordered ground
gap in the raw gauge. U,V are the upper position relative to ground
midpoint, and its unchanged nonnegative height. -/
def cf31COneTwoAerialGapQ31 (p : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1-1/2)^2+2*p.2^2+1/2)

def cf31COneTwoAerialGapParent31 (p : ℝ × ℝ) : CF31COneTwoGroundPairParentScalar31 :=
  ((p.1-1/2)/cf31COneTwoAerialGapQ31 p,p.2/cf31COneTwoAerialGapQ31 p,
    1/cf31COneTwoAerialGapQ31 p)

def cf31COneTwoAerialGapOfParent31 (x : CF31COneTwoGroundPairParentScalar31) : ℝ × ℝ :=
  (x.1/x.2.2+1/2,x.2.1/x.2.2)

def cf31COneTwoAerialGapTarget31 (i : Fin 3) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ cf31COneTwoAerialGapInterval31 i ∧ 0 ≤ p.2}

def cf31COneTwoAerialGapRead31 (w : cf31ARRTWOpenEllipsoidClosure31 0 2) : ℝ × ℝ :=
  cf31COneTwoAerialGapOfParent31 (cf31COneTwoGroundPairParentRead31 w)

def cf31COneTwoAerialGapSource31 (i : Fin 3) :
    Set (cf31ARRTWOpenEllipsoidClosure31 0 2) :=
  {w | 0 < cf31COneTwoParentD31 w.val ∧
    (cf31COneTwoAerialGapRead31 w).1 ∈ cf31COneTwoAerialGapInterval31 i}

theorem cf31COneTwoAerialGapQ_pos31 (p : ℝ × ℝ) : 0 < cf31COneTwoAerialGapQ31 p := by
  apply Real.sqrt_pos.mpr
  nlinarith only [sq_nonneg (p.1-(1/2:ℝ)),sq_nonneg p.2]

theorem cf31COneTwoAerialGapParent_continuous31 : Continuous cf31COneTwoAerialGapParent31 := by
  have ha : Continuous (fun p : ℝ × ℝ => p.1-1/2) := continuous_fst.sub continuous_const
  have hb : Continuous (fun p : ℝ × ℝ => p.2) := continuous_snd
  have hq : Continuous cf31COneTwoAerialGapQ31 :=
    Real.continuous_sqrt.comp (((ha.pow 2).add (continuous_const.mul (hb.pow 2))).add continuous_const)
  have hn (p : ℝ × ℝ) := (cf31COneTwoAerialGapQ_pos31 p).ne'
  exact (ha.div hq hn).prodMk ((hb.div hq hn).prodMk (continuous_const.div hq hn))

theorem cf31COneTwoAerialGapSource_isOpen31 (i : Fin 3) :
    IsOpen (cf31COneTwoAerialGapSource31 i) := by
  let C := cf31ARRTWOpenEllipsoidClosure31 0 2
  let D (w : C) := cf31COneTwoParentD31 w.val
  let O : Set C := {w | 0 < D w}
  have hs := cf31COneTwoGroundPairParentRead_continuous31
  have hO : IsOpen O := isOpen_lt continuous_const hs.snd.snd
  have hD : ContinuousOn D O := hs.snd.snd.continuousOn
  have hx : ContinuousOn (fun w : C => (cf31COneTwoAerialGapRead31 w).1) O :=
    (hs.fst.continuousOn.div hD (fun w hw => (show 0 < D w from hw).ne')).add continuousOn_const
  have e : cf31COneTwoAerialGapSource31 i =
      (fun w : C => (cf31COneTwoAerialGapRead31 w).1) ⁻¹' cf31COneTwoAerialGapInterval31 i ∩ O := by
    ext w
    exact and_comm
  rw [e]
  rw [Set.inter_comm]
  exact hx.isOpen_inter_preimage hO (cf31COneTwoAerialGapInterval_isOpen31 i)

theorem cf31COneTwoAerialGapParent_spherical31 (p : ℝ × ℝ) (hp : 0 ≤ p.2) :
    let z := cf31COneTwoAerialGapParent31 p
    0 ≤ z.2.1 ∧ 0 < z.2.2 ∧ z.1^2+2*z.2.1^2+z.2.2^2/2=1 := by
  intro z
  let q := cf31COneTwoAerialGapQ31 p
  have hq : 0 < q := cf31COneTwoAerialGapQ_pos31 p
  have he : q^2 = (p.1-1/2)^2+2*p.2^2+1/2 :=
    Real.sq_sqrt (by nlinarith only [sq_nonneg (p.1-(1/2:ℝ)),sq_nonneg p.2])
  refine ⟨div_nonneg hp hq.le,div_pos zero_lt_one hq,?_⟩
  change ((p.1-1/2)/q)^2+2*(p.2/q)^2+(1/q)^2/2=1
  calc
    _ = ((p.1-1/2)^2+2*p.2^2+1/2)/q^2 := by ring
    _ = _ := by rw [← he,div_self (pow_ne_zero 2 hq.ne')]

theorem cf31COneTwoAerialGapParent_read31 (p : ℝ × ℝ) :
    cf31COneTwoAerialGapOfParent31 (cf31COneTwoAerialGapParent31 p) = p := by
  let q := cf31COneTwoAerialGapQ31 p
  have hq : q ≠ 0 := (cf31COneTwoAerialGapQ_pos31 p).ne'
  apply Prod.ext
  · change ((p.1-1/2)/q)/(1/q)+1/2=p.1
    field_simp [hq] <;> ring
  · change (p.2/q)/(1/q)=p.2
    field_simp [hq]

theorem cf31COneTwoAerialGapParent_fromParent31 (x : CF31COneTwoGroundPairParentScalar31)
    (hD : 0 < x.2.2) (hM : x.1^2+2*x.2.1^2+x.2.2^2/2=1) :
    cf31COneTwoAerialGapParent31 (cf31COneTwoAerialGapOfParent31 x) = x := by
  let X := x.1
  let H := x.2.1
  let D := x.2.2
  let p := cf31COneTwoAerialGapOfParent31 x
  have hDn : D ≠ 0 := hD.ne'
  have e : p.1-1/2=X/D := add_sub_cancel_right _ _
  have hQ : cf31COneTwoAerialGapQ31 p = 1/D := by
    unfold cf31COneTwoAerialGapQ31
    rw [e]
    change Real.sqrt ((X/D)^2+2*(H/D)^2+1/2)=1/D
    have he : (X/D)^2+2*(H/D)^2+1/2=(1/D)^2 := by
      calc
        _ = (X^2+2*H^2+D^2/2)/D^2 := by field_simp [hDn]; ring
        _ = (1/D)^2 := by
          rw [show X^2+2*H^2+D^2/2=1 from hM]
          ring
    rw [he,Real.sqrt_sq (div_nonneg zero_le_one hD.le)]
  apply Prod.ext
  · change (p.1-1/2)/cf31COneTwoAerialGapQ31 p = X
    rw [e,hQ]
    field_simp [hDn]
  · apply Prod.ext
    · change (H/D)/cf31COneTwoAerialGapQ31 p = H
      rw [hQ]
      field_simp [hDn]
    · change 1/cf31COneTwoAerialGapQ31 p = D
      rw [hQ]
      field_simp [hD.ne']

/-- Range at the two-dimensional half-strip, not only on its open
positive part. In particular all three H=0 face interiors are points
of the literal original all-factor closure. -/
theorem cf31COneTwoAerialGap_fill31 (i : Fin 3) (p : ℝ × ℝ)
    (hp : p ∈ cf31COneTwoAerialGapTarget31 i) :
    ∃ w : cf31COneTwoAerialGapSource31 i,
      cf31COneTwoAerialGapRead31 w.val = p ∧
      cf31COneTwoGroundPairParentRead31 w.val = cf31COneTwoAerialGapParent31 p := by
  let z := cf31COneTwoAerialGapParent31 p
  obtain ⟨hH,hD,hM⟩ := cf31COneTwoAerialGapParent_spherical31 p hp.2
  obtain ⟨w,hw⟩ := cf31COneTwoGroundPairParentRead_memRange31 z.1 z.2.1 z.2.2 hH hD.le hM
  have e : cf31COneTwoGroundPairParentRead31 w = z := hw
  have hd : cf31COneTwoParentD31 w.val = z.2.2 :=
    congrArg (fun y : CF31COneTwoGroundPairParentScalar31 => y.2.2) e
  have em : cf31COneTwoAerialGapRead31 w = p :=
    (congrArg cf31COneTwoAerialGapOfParent31 e).trans (cf31COneTwoAerialGapParent_read31 p)
  refine ⟨⟨w,⟨?_,?_⟩⟩,em,e⟩
  · rw [hd]
    exact hD
  · rw [em]
    exact hp.1

theorem cf31COneTwoAerialGap_nativeGroundGaps31 (i : Fin 3)
    (w : cf31COneTwoAerialGapSource31 i) (j : Fin 2) :
    cf31COneTwoParentX31 w.val.val-(2*(j.val:ℝ)-1)*cf31COneTwoParentD31 w.val.val/2 ≠ 0 := by
  let X := cf31COneTwoParentX31 w.val.val
  let D := cf31COneTwoParentD31 w.val.val
  let a := (cf31COneTwoAerialGapRead31 w.val).1
  have hD : 0 < D := w.property.1
  have h := cf31COneTwoAerialGapInterval_noncollision31 w.property.2 j
  have ea : a = X/D+1/2 := rfl
  have e : (a-(j.val:ℝ))*D = X-(2*(j.val:ℝ)-1)*D/2 := by
    rw [ea]
    field_simp [hD.ne']; ring
  rw [← e]
  exact mul_ne_zero (sub_ne_zero.mpr h) hD.ne'

#print axioms cf31COneTwoAerialGapInterval_iff31
#print axioms cf31COneTwoAerialGapSource_isOpen31
#print axioms cf31COneTwoAerialGapParent_fromParent31
#print axioms cf31COneTwoAerialGap_fill31
#print axioms cf31COneTwoAerialGap_nativeGroundGaps31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
