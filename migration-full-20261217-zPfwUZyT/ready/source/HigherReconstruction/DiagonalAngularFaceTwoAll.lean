import HigherReconstruction.DiagonalAngularFaceTwoDomain
import HigherReconstruction.DiagonalAngularFaceRealCluster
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

namespace TwoAerial.All

abbrev Pick (n : ℕ) := Bool ⊕ (Bool × Fin n)
abbrev Axis (n : ℕ) := Fin 1 ⊕ Fin n

def reverse (e a c da dc : K) : K :=
  dArg (a,c) (da,dc) - dArg (-(e*a),2+e*c) (-(e*da),e*dc)

theorem reverse_away {e : K} (he : e ≠ 0) (a c da dc : K) (x dx : Fin n → K) :
    form (chart e a c x) (velocity e da dc dx) 1 (.inl 0) =
      reverse e a c da dc := by
  change dArg (0-e*a,1-(1+e*c)) (0-e*da,0-e*dc) -
    dArg (0-e*a,1-(-(1+e*c))) (0-e*da,0-(-(e*dc))) = _
  have s := InteriorFace.common_scale (a,c) (da,dc) (t := -e) (neg_ne_zero.mpr he)
  simp only [zero_sub,sub_neg_eq_add,zero_add]
  rw [show 1-(1+e*c) = -(e*c) by ring,show 1+(1+e*c) = 2+e*c by ring]
  simpa only [neg_mul,reverse] using congrArg
    (fun v => v - dArg (-(e*a),2+e*c) (-(e*da),e*dc)) s

theorem reversed_at (a c da dc : K) :
    reverse 0 a c da dc = dArg (a,c) (da,dc) := by
  simp [reverse,dArg]

def edge (p : Pick n) : Fin 2 × Vertex 1 n :=
  match p with
  | .inl false => (0,.inl 1)
  | .inl true => (1,.inl 0)
  | .inr (false,i) => (0,.inr i)
  | .inr (true,i) => (1,.inr i)

def ratio (P : Pick n) (e a c da dc : K) (x dx : Fin n → K) : K :=
  match P with
  | .inl false => internal e a c da dc
  | .inl true => reverse e a c da dc
  | .inr (false,i) => RealCluster.ground (x i) (dx i)
  | .inr (true,i) => external e a c da dc (x i) (dx i)

theorem away (P : Pick n) {e : K} (he : e ≠ 0) (a c da dc : K) (x dx : Fin n → K) :
    form (chart e a c x) (velocity e da dc dx) (edge P).1 (edge P).2 =
      ratio P e a c da dc x dx := by
  rcases P with b|⟨b,i⟩ <;> cases b
  · exact internal_away he a c da dc x dx
  · exact reverse_away he a c da dc x dx
  · exact anchored_ground e a c da dc x dx i
  · exact external_every e a c da dc x dx i

def label : Pick n → Axis n
  | .inl _ => .inl 0
  | .inr (_,i) => .inr i

def unlabel : Axis n → Pick n
  | .inl _ => .inl false
  | .inr i => .inr (true,i)

theorem at_face (P : Pick n) (a c da dc : K) (x dx : Fin n → K) :
    ratio P 0 a c da dc x dx =
      match label P with
      | .inl _ => dArg (a,c) (da,dc)
      | .inr i => RealCluster.ground (x i) (dx i) := by
  rcases P with b|⟨b,i⟩ <;> cases b <;>
    simp [ratio,label,internal_zero,reversed_at,external_zero,RealCluster.ground]

def table (P : Axis n → Pick n) (e a c : K) (x : Fin n → K) :
    Matrix (Axis n) (Axis n) K :=
  Matrix.of fun i j =>
    match j with
    | .inl _ => ratio (P i) e a c (-c) a x (fun _ => 0)
    | .inr j => ratio (P i) e a c 0 0 x (Pi.single j 1)

theorem table_face (P : Axis n → Pick n) (a c : K) (h : radius (a,c) = 1) (x : Fin n → K) :
    table P 0 a c x = (restricted a c x).submatrix (label ∘ P) id := by
  ext i j
  rcases j with j|j
  · change ratio (P i) 0 a c (-c) a x (fun _ => 0) = restricted a c x (label (P i)) (.inl j)
    rw [at_face]
    cases label (P i) with
    | inl l =>
      have u := InteriorFace.angular_unit (a,c) h
      simpa [restricted,angular_column a c h 0] using u
    | inr k => simp [restricted,angular_column a c h (x k),RealCluster.ground_eval]
  · change ratio (P i) 0 a c 0 0 x (Pi.single j 1) = restricted a c x (label (P i)) (.inr j)
    rw [at_face]
    cases label (P i) <;> simp [restricted,internal_zero,external_zero,RealCluster.ground,dArg]

theorem duplicate (P : Axis n → Pick n) (a c : K) (h : radius (a,c) = 1)
    (x : Fin n → K) {i j : Axis n} (ne : i ≠ j) (eq : label (P i) = label (P j)) :
    (table P 0 a c x).det = 0 := by
  rw [table_face P a c h]
  exact Matrix.det_zero_of_row_eq ne (funext fun k => by simp [Matrix.submatrix,eq])

theorem permuted (P : Axis n → Pick n) (π : Equiv.Perm (Axis n)) (hp : label ∘ P = π)
    (a c : K) (h : radius (a,c) = 1) (x : Chart K 0 n) :
    (table P 0 a c (fun j => x (.inr j))).det =
      (Equiv.Perm.sign π : ℤ) * ((graph n).rows x).det := by
  rw [table_face P a c h,hp,Matrix.det_permute]
  exact congrArg (fun d : K => (Equiv.Perm.sign π : ℤ) * d) (selected_det a c h x)

theorem cases_det (P : Axis n → Pick n) (a c : K) (h : radius (a,c) = 1) (x : Chart K 0 n) :
    (table P 0 a c (fun j => x (.inr j))).det = 0 ∨
      ∃ π : Equiv.Perm (Axis n), label ∘ P = π ∧
        (table P 0 a c (fun j => x (.inr j))).det =
          (Equiv.Perm.sign π : ℤ) * ((graph n).rows x).det := by
  by_cases hi : Function.Injective (label ∘ P)
  · let π := Equiv.ofBijective (label ∘ P) ⟨hi,Finite.surjective_of_injective hi⟩
    exact Or.inr ⟨π,rfl,permuted P π rfl a c h x⟩
  · left
    by_contra hn
    apply hi
    intro i j e
    by_contra ne
    exact hn (duplicate P a c h _ ne e)

#print axioms reverse_away
#print axioms away
#print axioms at_face
#print axioms table_face
#print axioms duplicate
#print axioms permuted
#print axioms cases_det
end TwoAerial.All

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

