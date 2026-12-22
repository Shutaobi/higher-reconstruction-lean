import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoClosedTripleHalfEllipse31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleFacetEndpoint31

/-! The explicit inverse on the original mixed collar, using the
positive root for the whole-factor ground separation and the same
normalized invariant triple as the compactification. Positive r uses
a genuine strict original configuration; r=0 uses exact compact
facet membership. These are the original parent and triple coordinates
surjecting onto a small parameter half-ellipse collar, not yet a
declaration of smooth chart compatibility. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoCollarRadicand31 (r u v : ℝ) : ℝ :=
  cf31COneTwoRadialRadicand31 (r*u) (r*v)

def cf31COneTwoCollarD31 (j : Fin 2) (r u v : ℝ) : ℝ :=
  cf31COneTwoRadialRoot31 (cf31COneTwoGroundSide31 j) (r*u) (r*v)

def cf31COneTwoCollarX31 (j : Fin 2) (r u v : ℝ) : ℝ :=
  r*u+cf31COneTwoGroundSide31 j*cf31COneTwoCollarD31 j r u v/2

private theorem cf31COneTwoCollar_sphere31 (j : Fin 2) (r u v : ℝ)
    (h₀ : 0 ≤ cf31COneTwoCollarRadicand31 r u v) :
    (cf31COneTwoCollarX31 j r u v)^2+2*(r*v)^2+(cf31COneTwoCollarD31 j r u v)^2/2 = 1 :=
  cf31COneTwoRadialRoot_sphere31 (cf31COneTwoGroundSide31 j) (r*u) (r*v)
    (cf31COneTwoGroundSide_square31 j) h₀

private theorem cf31COneTwoCollar_delta31 (j : Fin 2) (r u v : ℝ) :
    cf31COneTwoParentDelta31 j (cf31COneTwoCollarX31 j r u v) (cf31COneTwoCollarD31 j r u v) =
      r*u := by
  unfold cf31COneTwoParentDelta31 cf31COneTwoCollarX31
  exact add_sub_cancel_right _ _

private theorem cf31COneTwoCollar_radius31 (r u v : ℝ) (hr : 0 ≤ r)
    (hE : (2/3:ℝ)*u^2+2*v^2 = 1) :
    cf31COneTwoTripleRadius31 (r*u) (r*v) = r := by
  change Real.sqrt ((2/3:ℝ)*(r*u)^2+2*(r*v)^2) = r
  have e : (2/3:ℝ)*(r*u)^2+2*(r*v)^2 = r^2 := by
    calc
      _ = r^2*((2/3:ℝ)*u^2+2*v^2) := by ring
      _ = r^2 := by rw [hE,mul_one]
  rw [e,Real.sqrt_sq hr]

/-- Exact right inverse over the face and genuine strict interior.
The tiny remaining case r>0,v=0 is a neighboring escaping face,
not a strictly positive raw configuration. -/
theorem cf31COneTwoCollar_rightInverse31 (j : Fin 2) (r u v : ℝ)
    (hr : 0 ≤ r) (hv : 0 ≤ v) (hstrict : r = 0 ∨ 0 < v)
    (hE : (2/3:ℝ)*u^2+2*v^2 = 1)
    (h₀ : 0 < cf31COneTwoCollarRadicand31 r u v)
    (hD : 0 < cf31COneTwoCollarD31 j r u v) :
    ∃ w : cf31ARRTWOpenEllipsoidClosure31 0 2,
      cf31COneTwoParentX31 w.val = cf31COneTwoCollarX31 j r u v ∧
      cf31COneTwoParentH31 w.val = r*v ∧ cf31COneTwoParentD31 w.val = cf31COneTwoCollarD31 j r u v ∧
      cf31COneTwoTripleDirection31 j w.val = (u,v) ∧
      cf31COneTwoActualTripleScale31 j w.val = r := by
  by_cases er : r = 0
  · subst r
    obtain ⟨w,hx,hy,hd,hp,_,hg⟩ := cf31COneTwoTripleFacet_exists31 j u v hv hE
    have eD : cf31COneTwoCollarD31 j 0 u v = cf31COneTwoTripleFaceGroundGap31 := by
      have h := cf31COneTwoInwardGroundGap_zero31 (cf31COneTwoGroundSide31 j) u v
      simpa only [cf31COneTwoCollarD31,cf31COneTwoInwardGroundGap31,
        cf31COneTwoInwardDelta31,cf31COneTwoInwardHeight31,zero_mul] using h
    have eX : cf31COneTwoCollarX31 j 0 u v = cf31COneTwoGroundSide31 j*cf31COneTwoTripleFaceGroundGap31/2 := by
      unfold cf31COneTwoCollarX31
      rw [eD,zero_mul,zero_add]
    have hr' := (cf31COneTwoActualTripleScale_read31 j w.val w.property).2.2
    have hdelta : cf31COneTwoParentDelta31 j (cf31COneTwoParentX31 w.val) (cf31COneTwoParentD31 w.val) = 0 := by
      rw [hx,hd]
      unfold cf31COneTwoParentDelta31
      exact sub_self _
    rw [hdelta,hy] at hr'
    have hr'' : cf31COneTwoActualTripleScale31 j w.val = 0 := by
      unfold cf31COneTwoTripleRadius31 at hr'
      norm_num at hr'
      exact hr'
    refine ⟨w,hx.trans eX.symm,hy.trans (zero_mul _).symm,hd.trans eD.symm,?_,hr''⟩
    change (((w.val (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleUpper31 j)).1 -
        ((w.val (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleGround31 j)).1,
      ((w.val (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleUpper31 j)).2) = (u,v)
    rw [hp,hg]
    apply Prod.ext
    · change u/3-(-2*u/3) = u
      ring
    · rfl
  · have hR : 0 < r := lt_of_le_of_ne hr (Ne.symm er)
    have hV : 0 < v := hstrict.resolve_left er
    let X := cf31COneTwoCollarX31 j r u v
    let D := cf31COneTwoCollarD31 j r u v
    have hH : 0 < r*v := mul_pos hR hV
    have hM : X^2+2*(r*v)^2+D^2/2 = 1 := cf31COneTwoCollar_sphere31 j r u v h₀.le
    let U := cf31COneTwoParentPositiveConfig31 X (r*v) D hH hD
    let w : cf31ARRTWOpenEllipsoidClosure31 0 2 := ⟨cf31ARRTWOpenEllipsoid31 U,
      subset_closure ⟨U,rfl⟩⟩
    have ea : cf31COneTwoParentAt31 w.val cf31COneTwoUpper31 = (X/2,r*v) :=
      cf31COneTwoParentPositive_wholeRead31 X (r*v) D hH hD hM cf31COneTwoUpper31
    have eg (k : Fin 2) : cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 k) =
        (cf31COneTwoParentRawGround31 X D k,(0:ℝ)) :=
      cf31COneTwoParentPositive_wholeRead31 X (r*v) D hH hD hM (cf31COneTwoGround31 k)
    have eg0 : cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 0) = (-X/2-D/2,0) := by
      rw [eg 0]
      apply Prod.ext
      · unfold cf31COneTwoParentRawGround31
        have e : ((0:Fin 2).val : ℝ) = 0 := by norm_num
        rw [e]
        ring
      · rfl
    have eg1 : cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 1) = (-X/2+D/2,0) := by
      rw [eg 1]
      apply Prod.ext
      · unfold cf31COneTwoParentRawGround31
        have e : ((1:Fin 2).val : ℝ) = 1 := by norm_num
        rw [e]
        ring
      · rfl
    have hx : cf31COneTwoParentX31 w.val = X := by
      unfold cf31COneTwoParentX31
      rw [ea,eg0,eg1]
      change X/2-((-X/2-D/2)+(-X/2+D/2))/2 = X
      ring
    have hdd : cf31COneTwoParentD31 w.val = D := by
      unfold cf31COneTwoParentD31
      rw [eg0,eg1]
      change (-X/2+D/2)-(-X/2-D/2) = D
      ring
    have hh : cf31COneTwoParentH31 w.val = r*v := congrArg Prod.snd ea
    have eδ : cf31COneTwoParentDelta31 j X D = r*u := cf31COneTwoCollar_delta31 j r u v
    have eρ : cf31COneTwoTripleRadius31 (r*u) (r*v) = r := cf31COneTwoCollar_radius31 r u v hr hE
    have eScale := (cf31COneTwoActualTripleScale_read31 j w.val w.property).2.2
    change cf31COneTwoActualTripleScale31 j w.val =
      cf31COneTwoTripleRadius31 (cf31COneTwoParentDelta31 j (cf31COneTwoParentX31 w.val)
        (cf31COneTwoParentD31 w.val)) (cf31COneTwoParentH31 w.val) at eScale
    rw [hx,hdd,hh,eδ,eρ] at eScale
    have eU := cf31COneTwoParentPositive_tripleRead31 j X (r*v) D hH hD hM
    dsimp only at eU
    rw [eδ,eρ] at eU
    have ec (q : ℝ) : (r*q)/r = q := by
      rw [mul_comm]
      exact mul_div_cancel_right₀ q er
    rw [ec u,ec v] at eU
    refine ⟨w,hx,hh,hdd,?_,eScale⟩
    change (((w.val (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleUpper31 j)).1 -
        ((w.val (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleGround31 j)).1,
      ((w.val (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleUpper31 j)).2) = (u,v)
    have huRead : (w.val (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleUpper31 j) = (u/3,v) := eU.1
    have hgRead : (w.val (cf31COneTwoTriple31 j)).val (cf31COneTwoTripleGround31 j) = (-2*u/3,0) := eU.2.2
    rw [huRead,hgRead]
    apply Prod.ext
    · change u/3-(-2*u/3) = u
      ring
    · rfl

#print axioms cf31COneTwoCollar_rightInverse31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
