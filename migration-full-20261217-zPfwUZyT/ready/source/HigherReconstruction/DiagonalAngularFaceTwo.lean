import HigherReconstruction.DiagonalAngularFaceInterior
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

namespace TwoAerial

/- First aerial point (0,1); second (e*a,1+e*c); first fixed in the
compactification chart. (da,dc) is an angular tangent, e held fixed.
The one internal arrow is p→q. Ground arrows are q→x or p→x. -/
def chart (e a c : K) (x : Fin n → K) : Chart K 1 n
  | .inl (_,false) => e*a
  | .inl (_,true) => 1+e*c
  | .inr j => x j

def velocity (e da dc : K) (dx : Fin n → K) : Chart K 1 n
  | .inl (_,false) => e*da
  | .inl (_,true) => e*dc
  | .inr j => dx j

def internal (e a c da dc : K) : K :=
  dArg (a,c) (da,dc) - dArg (e*a,2+e*c) (e*da,e*dc)

def external (e a c da dc x dx : K) : K :=
  dArg (x-e*a,-(1+e*c)) (dx-e*da,-(e*dc)) -
    dArg (x-e*a,1+e*c) (dx-e*da,e*dc)

theorem internal_away {e : K} (he : e ≠ 0) (a c da dc : K) (x dx : Fin n → K) :
    form (chart e a c x) (velocity e da dc dx) 0 (.inl 1) =
      internal e a c da dc := by
  change dArg (e*a-0,1+e*c-1) (e*da-0,e*dc-0) -
    dArg (e*a-0,1+e*c-(-1)) (e*da-0,e*dc-(-0)) = _
  rw [sub_zero,add_sub_cancel_left,sub_zero,sub_zero,
    InteriorFace.common_scale (a,c) (da,dc) he]
  simp only [sub_zero,neg_zero,sub_neg_eq_add]
  rw [internal]
  rw [show 1 + e*c + 1 = 2 + e*c by ring]

theorem external_every (e a c da dc : K) (x dx : Fin n → K) (j : Fin n) :
    form (chart e a c x) (velocity e da dc dx) 1 (.inr j) =
      external e a c da dc (x j) (dx j) := by
  change dArg (x j-e*a,0-(1+e*c)) (dx j-e*da,0-e*dc) -
    dArg (x j-e*a,0-(-(1+e*c))) (dx j-e*da,0-(-(e*dc))) = _
  simp only [zero_sub,neg_neg,external]

theorem anchored_ground (e a c da dc : K) (x dx : Fin n → K) (j : Fin n) :
    form (chart e a c x) (velocity e da dc dx) 0 (.inr j) =
      dArg (x j,-1) (dx j,0) - dArg (x j,1) (dx j,0) := by
  change dArg (x j-0,0-1) (dx j-0,0-0) -
    dArg (x j-0,0-(-1)) (dx j-0,0-(-0)) = _
  simp

theorem internal_zero (a c da dc : K) :
    internal 0 a c da dc = dArg (a,c) (da,dc) := by
  simp [internal,dArg]

theorem external_zero (a c da dc x dx : K) :
    external 0 a c da dc x dx = dArg (x,-1) (dx,0) - dArg (x,1) (dx,0) := by
  simp [external]

theorem angular_column (a c : K) (h : radius (a,c) = 1) (x : K) :
    internal 0 a c (-c) a = 1 ∧ external 0 a c (-c) a x 0 = 0 := by
  rw [internal_zero,InteriorFace.angular_unit (a,c) h,external_zero]
  simp [dArg]

/-- With positive cluster-radius parameter e, the selected interior angle
has removable scale on the oriented angular column. Specialization at
zero is carried out on these *regularized* rational expressions, not
by evaluating the original singular form at coincident points. -/
def restricted (a c : K) (x : Fin n → K) : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) K :=
  Matrix.of fun i j =>
    match i,j with
    | .inl _,.inl _ => internal 0 a c (-c) a
    | .inl _,.inr _ => internal 0 a c 0 0
    | .inr i,.inl _ => external 0 a c (-c) a (x i) 0
    | .inr i,.inr j => external 0 a c 0 0 (x i) ((Pi.single j (1:K) : Fin n → K) i)

def outer (x : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => dArg (x i,-1) ((Pi.single j (1:K) : Fin n → K) i,0) -
    dArg (x i,1) ((Pi.single j (1:K) : Fin n → K) i,0)

theorem actual_block (a c : K) (h : radius (a,c) = 1) (x : Fin n → K) :
    restricted a c x = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 (outer x) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · have eq : i = j := Subsingleton.elim i j
    simp [restricted,Matrix.fromBlocks,eq,(angular_column a c h 0).1]
  · simp [restricted,Matrix.fromBlocks,internal_zero,dArg]
  · simp [restricted,Matrix.fromBlocks,(angular_column a c h (x i)).2]
  · simp [restricted,Matrix.fromBlocks,outer,external_zero]

def selected (e a c : K) (x : Fin n → K) : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) K :=
  Matrix.of fun i j =>
    let v := match j with
      | .inl _ => velocity e (-c) a (fun _ => 0)
      | .inr j => velocity e 0 0 (Pi.single j 1)
    match i with
      | .inl _ => form (chart e a c x) v 0 (.inl 1)
      | .inr i => form (chart e a c x) v 1 (.inr i)

def regular (e a c : K) (x : Fin n → K) : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) K :=
  Matrix.of fun i j =>
    match i,j with
    | .inl _,.inl _ => internal e a c (-c) a
    | .inl _,.inr _ => internal e a c 0 0
    | .inr i,.inl _ => external e a c (-c) a (x i) 0
    | .inr i,.inr j => external e a c 0 0 (x i) ((Pi.single j (1:K) : Fin n → K) i)

theorem selected_away {e : K} (he : e ≠ 0) (a c : K) (x : Fin n → K) :
    selected e a c x = regular e a c x := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact internal_away he a c (-c) a x _
  · exact internal_away he a c 0 0 x _
  · exact external_every e a c (-c) a x _ i
  · exact external_every e a c 0 0 x _ i

theorem actual_restriction (a c : K) (h : radius (a,c) = 1) (x : Chart K 0 n) :
    regular 0 a c (fun i => x (.inr i)) =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0
        (((graph n).rows x).submatrix (down n).symm (down n).symm) := by
  rw [show regular 0 a c (fun i => x (.inr i)) = restricted a c (fun i => x (.inr i)) from rfl,
    actual_block a c h]
  congr 1
  ext i j
  change _ = form x (Pi.single (.inr j) 1) 0 (.inr i)
  rw [form,speed_ground]
  have t : tangent (b:=0) (Pi.single (.inr j) (1:K)) (.inr i) =
      ((Pi.single j (1:K) : Fin n → K) i,0) := by
    change ((Pi.single (.inr j) (1:K) : Chart K 0 n) (.inr i),0) = _
    simp only [Pi.single_apply,Sum.inr.injEq]
  rw [t]
  simp [outer,point,aerial,bar]

theorem selected_det (a c : K) (h : radius (a,c) = 1) (x : Chart K 0 n) :
    (regular 0 a c (fun i => x (.inr i))).det = ((graph n).rows x).det := by
  rw [actual_restriction a c h,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul,
    Matrix.det_submatrix_equiv_self]

/-- Denominators in the regularized formulas at the face: internal unit
radius, mirrored internal radius 4, and the two external radii x²+1.
No original singular (e²-scaled) denominator is evaluated at zero. -/
theorem specialized_radii (a c x : K) (h : radius (a,c) = 1) :
    radius (a,c) = 1 ∧ radius ((0,2) : K × K) = 4 ∧
    radius (x,-1) = x*x+1 ∧ radius (x,1) = x*x+1 := by
  exact ⟨h, by norm_num [radius], by simp [radius], by simp [radius]⟩

variable [LinearOrder K] (A : Analytic K k)

abbrev Circle (K : Type z) [Field K] := {p : K × K // radius p = 1}

structure Integral (A : Analytic K k) (n : ℕ) where
  circle : (Circle K → K) → K
  full_angle : circle 1 = A.τ
  product : (Circle K × OpenChart K 0 n → K) → K
  face : K
  orient : K
  restriction : face = orient * product (fun z =>
    (regular 0 z.1.val.1 z.1.val.2 (fun i => z.2.val (.inr i))).det)
  fubini : product (fun z => ((graph n).rows z.2.val).det) =
    circle 1 * A.chart 0 n (fun x => ((graph n).rows x.val).det)

omit [CharZero k] in
theorem normalized_face (V : Integral A n) :
    A.scalar (V.face / A.τ ^ (Fintype.card (Slot 1 n) - 1)) =
      A.scalar V.orient * (A.volumes 0 n).weight (graph n) := by
  have h : (fun z : Circle K × OpenChart K 0 n =>
      (regular 0 z.1.val.1 z.1.val.2 (fun i => z.2.val (.inr i))).det) =
    fun z => ((graph n).rows z.2.val).det :=
    funext fun z => selected_det z.1.val.1 z.1.val.2 z.1.property z.2.val
  rw [V.restriction,h,V.fubini,V.full_angle,Measure.weight]
  change A.scalar (_ / _) = A.scalar _ * A.scalar (_ / _)
  rw [← map_mul]
  congr 1
  have hd : Fintype.card (Slot 1 n) - 1 = Fintype.card (Slot 0 n) + 1 := by
    rw [Angle.dimension,Angle.dimension]
    omega
  rw [hd,pow_succ,← mul_assoc,mul_comm V.orient A.τ,
    mul_assoc, mul_comm (A.τ ^ Fintype.card (Slot 0 n)) A.τ,
    mul_div_mul_left _ _ A.nonzero,mul_div_assoc]

#print axioms normalized_face
#print axioms specialized_radii
#print axioms selected_away
#print axioms actual_restriction
#print axioms selected_det
#print axioms internal_away
#print axioms external_every
#print axioms anchored_ground
#print axioms actual_block
end TwoAerial

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

