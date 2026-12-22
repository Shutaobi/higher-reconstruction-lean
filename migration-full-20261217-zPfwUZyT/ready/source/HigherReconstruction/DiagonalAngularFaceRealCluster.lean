import HigherReconstruction.DiagonalAngularFaceTwoDomain
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace RealCluster

def chart (e t y : K) : Chart K 1 1
  | .inl (_,false) => t
  | .inl (_,true) => e
  | .inr _ => t+e*y

def velocity (e dt dy : K) : Chart K 1 1
  | .inl (_,false) => dt
  | .inl (_,true) => 0
  | .inr _ => dt+e*dy

def ground (x dx : K) : K :=
  dArg (x,-1) (dx,0) - dArg (x,1) (dx,0)

theorem inner {e : K} (he : e ≠ 0) (t y dt dy : K) :
    form (chart e t y) (velocity e dt dy) 1 (.inr 0) = ground y dy := by
  change dArg (t+e*y-t,0-e) (dt+e*dy-dt,0-0) -
    dArg (t+e*y-t,0-(-e)) (dt+e*dy-dt,0-(-0)) = _
  simp only [add_sub_cancel_left,zero_sub,neg_neg,neg_zero]
  rw [show -e = e * (-1) by ring]
  unfold ground
  rw [show dArg (e*y,e*(-1)) (e*dy,0) = dArg (y,-1) (dy,0) by
    simpa only [mul_zero] using (InteriorFace.common_scale (y,-1) (dy,0) he)]
  simpa only [mul_one,mul_zero] using congrArg (fun u => dArg (y,-1) (dy,0) - u)
    (InteriorFace.common_scale (y,1) (dy,0) he)

theorem outer (e t y dt dy : K) :
    form (chart e t y) (velocity e dt dy) 0 (.inr 0) = ground (t+e*y) (dt+e*dy) := by
  change dArg (t+e*y-0,0-1) (dt+e*dy-0,0-0) -
    dArg (t+e*y-0,0-(-1)) (dt+e*dy-0,0-(-0)) = _
  simp [ground]

theorem ground_eval (x dx : K) : ground x dx = dx * (2/(x^2+1)) := by
  simp [ground,dArg,radius,pow_two,div_eq_mul_inv]
  ring

/-- Edge order: inner then outer. Tangent order: y then t. -/
def selected (e t y : K) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K :=
  Matrix.of fun i j =>
    let s : Fin 2 := match i with | .inl _ => 1 | .inr _ => 0
    let v := match j with
      | .inl _ => velocity e 0 1
      | .inr _ => velocity e 1 0
    form (chart e t y) v s (.inr 0)

def regular (e t y : K) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K :=
  Matrix.of fun i j =>
    let d : K × K := match j with | .inl _ => (0,1) | .inr _ => (1,0)
    match i with
    | .inl _ => ground y d.2
    | .inr _ => ground (t+e*y) (d.1+e*d.2)

theorem selected_away {e : K} (he : e ≠ 0) (t y : K) :
    selected e t y = regular e t y := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact inner he t y 0 1
  · exact inner he t y 1 0
  · exact outer e t y 0 1
  · exact outer e t y 1 0

theorem actual_block (t y : K) :
    regular 0 t y = Matrix.fromBlocks
      (Matrix.of (fun _ _ : Fin 1 => 2/(y^2+1))) 0 0
      (Matrix.of (fun _ _ : Fin 1 => 2/(t^2+1))) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [regular,Matrix.fromBlocks,ground_eval]

theorem actual_det (t y : K) :
    (regular 0 t y).det = (2/(y^2+1)) * (2/(t^2+1)) := by
  rw [actual_block,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fin_one,Matrix.det_fin_one]
  rfl

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem admissible {e : K} (he : 0 < e) (hf : e < 1) (t y : K) :
    ∃ X : OpenChart K 1 1, X.val = chart e t y := by
  refine ⟨⟨chart e t y,?_,?_,?_⟩,rfl⟩
  · intro i
    fin_cases i
    · exact zero_lt_one
    · exact he
  · intro i j hij
    have hn : aerial (chart e t y) 0 ≠ aerial (chart e t y) 1 := by
      intro h
      exact hf.ne (congrArg Prod.snd h).symm
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hn hij).elim
    · exact (hn hij.symm).elim
    · rfl
  · intro i j hij
    exact (not_lt_of_ge (show j ≤ i by have h : j = i := Subsingleton.elim j i; rw [h]) hij).elim

theorem regular_at_face (t y : K) : 0 < y^2+1 ∧ 0 < t^2+1 :=
  ⟨add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one,
    add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one⟩

omit [IsStrictOrderedRing K] in
structure Integral (A : Analytic K k) where
  product : (K × K → K) → K
  face : K
  orient : K
  restrict : face = orient * product (fun z => (regular 0 z.2 z.1).det)
  fubini : product (fun z => cauchy z.1 * cauchy z.2) =
    A.axis cauchy * A.axis cauchy

omit [IsStrictOrderedRing K] [CharZero k] in
theorem normalized (A : Analytic K k) (D : Integral A) :
    A.scalar (D.face / A.τ ^ (Fintype.card (Slot 1 1) - 1)) = A.scalar D.orient := by
  have h : (fun z : K × K => (regular 0 z.2 z.1).det) =
    fun z => cauchy z.1 * cauchy z.2 := by
    funext z
    rw [actual_det]
    rfl
  rw [D.restrict,h,D.fubini,A.one_axis,Angle.dimension]
  norm_num
  have hτ : A.scalar A.τ ≠ 0 := fun h => A.nonzero (A.scalar.injective (h.trans A.scalar.map_zero.symm))
  rw [pow_two,mul_div_assoc,div_self (mul_ne_zero hτ hτ),mul_one]

omit [IsStrictOrderedRing K] in
theorem chart_inverse (X : OpenChart K 1 1) :
    let e := X.val (.inl (0,true))
    let t := X.val (.inl (0,false))
    chart e t ((X.val (.inr 0)-t)/e) = X.val := by
  intro e t
  have he : 0 < e := X.property.1 1
  have hz : e ≠ 0 := ne_of_gt he
  funext i
  rcases i with ⟨i,q⟩|i
  · have h : i = 0 := Subsingleton.elim i 0
    subst i
    cases q <;> rfl
  · have h : i = 0 := Subsingleton.elim i 0
    subst i
    change t + e * ((X.val (.inr 0)-t)/e) = X.val (.inr 0)
    rw [← mul_div_assoc,mul_comm e, mul_div_cancel_right₀ _ hz,add_sub_cancel]

omit [IsStrictOrderedRing K] [CharZero k] in
theorem normalized_product (A : Analytic K k) (D : Integral A) :
    A.scalar (D.face / A.τ ^ (Fintype.card (Slot 1 1) - 1)) =
      A.scalar D.orient * (A.volumes 0 1).weight (graph 1) *
        (A.volumes 0 1).weight (graph 1) := by
  rw [normalized A D,A.graph_weight]
  norm_num

#print axioms chart_inverse
#print axioms normalized_product
#print axioms normalized
#print axioms inner
#print axioms outer
#print axioms selected_away
#print axioms actual_block
#print axioms actual_det
#print axioms admissible
#print axioms regular_at_face
end RealCluster

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

