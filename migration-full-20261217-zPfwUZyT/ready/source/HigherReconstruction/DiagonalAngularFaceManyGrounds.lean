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

namespace ManyGrounds
open RealCluster (ground)

/- One aerial (t,e) collapses at the chosen ground mark j. All other
ground coordinates are literal outside coordinates in the original
ground order; only the jth coordinate is blown up. -/
def chart (j : Fin n) (e y : K) (x : Fin n → K) : Chart K 1 n
  | .inl (_,false) => x j
  | .inl (_,true) => e
  | .inr i => if i = j then x j + e*y else x i

def velocity (j : Fin n) (e dy : K) (dx : Fin n → K) : Chart K 1 n
  | .inl (_,false) => dx j
  | .inl (_,true) => 0
  | .inr i => if i = j then dx j + e*dy else dx i

def outerGround (j i : Fin n) (e y dy : K) (x dx : Fin n → K) : K :=
  ground ((chart j e y x) (.inr i)) ((velocity j e dy dx) (.inr i))

def movingOther (e z dz : K) : K :=
  dArg (z,-e) (dz,0) - dArg (z,e) (dz,0)

theorem anchored (j i : Fin n) (e y dy : K) (x dx : Fin n → K) :
    form (chart j e y x) (velocity j e dy dx) 0 (.inr i) =
      outerGround j i e y dy x dx := by
  simp [form,point,aerial,bar,tangent,speed,outerGround,ground,chart,velocity]

theorem moving_same (j : Fin n) {e : K} (he : e ≠ 0) (y dy : K) (x dx : Fin n → K) :
    form (chart j e y x) (velocity j e dy dx) 1 (.inr j) = ground y dy := by
  have h := RealCluster.inner he (x j) y (dx j) dy
  change dArg ((if j = j then x j + e*y else x j)-x j,0-e)
      ((if j = j then dx j + e*dy else dx j)-dx j,0-0) -
    dArg ((if j = j then x j + e*y else x j)-x j,0-(-e))
      ((if j = j then dx j + e*dy else dx j)-dx j,0-(-0)) = _
  simpa only [if_pos rfl] using h

theorem moving_other (j i : Fin n) (h : i ≠ j) (e y dy : K) (x dx : Fin n → K) :
    form (chart j e y x) (velocity j e dy dx) 1 (.inr i) =
      movingOther e (x i-x j) (dx i-dx j) := by
  change dArg ((if i = j then x j + e*y else x i)-x j,0-e)
      ((if i = j then dx j + e*dy else dx i)-dx j,0-0) -
      dArg ((if i = j then x j + e*y else x i)-x j,0-(-e))
      ((if i = j then dx j + e*dy else dx i)-dx j,0-(-0)) = _
  simp [h,movingOther]

def row (j : Fin n) (s : Fin 2) (i : Fin n) (e y dy : K) (x dx : Fin n → K) :=
  if s = 0 then outerGround j i e y dy x dx else
  if i = j then ground y dy else movingOther e (x i-x j) (dx i-dx j)

theorem row_away (j : Fin n) (s : Fin 2) (i : Fin n) {e : K} (he : e ≠ 0)
    (y dy : K) (x dx : Fin n → K) :
    form (chart j e y x) (velocity j e dy dx) s (.inr i) = row j s i e y dy x dx := by
  fin_cases s
  · exact anchored j i e y dy x dx
  · by_cases h : i = j
    · subst i
      have v := moving_same j he y dy x dx
      simpa [row] using v
    · have v := moving_other j i h e y dy x dx
      simpa [row,h] using v

theorem row_face (j : Fin n) (s : Fin 2) (i : Fin n) (y dy : K) (x dx : Fin n → K) :
    row j s i 0 y dy x dx =
      if s = 0 then ground (x i) (dx i) else if i = j then ground y dy else 0 := by
  by_cases e : i = j <;> simp [row,outerGround,chart,velocity,e,movingOther]

/-- Arbitrary ordered row selection, including excess or repeated rows.
The one extra angular-scale coordinate is excluded from the face;
the columns here are y and all ground axes in original ground order. -/
def selected (j : Fin n) (S : Fin 1 ⊕ Fin n → Fin 2 × Fin n) (e y : K)
    (x : Fin n → K) : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) K :=
  Matrix.of fun r c =>
    match c with
    | .inl _ => row j (S r).1 (S r).2 e y 1 x (fun _ => 0)
    | .inr i => row j (S r).1 (S r).2 e y 0 x (Pi.single i 1)

theorem killed_row (j : Fin n) (S : Fin 1 ⊕ Fin n → Fin 2 × Fin n)
    (y : K) (x : Fin n → K) (r : Fin 1 ⊕ Fin n)
    (hs : (S r).1 ≠ 0) (hi : (S r).2 ≠ j) :
    (selected j S 0 y x).det = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero r
  intro c
  cases c <;> simp [selected,row_face,hs,hi]

theorem missing_inner (j : Fin n) (S : Fin 1 ⊕ Fin n → Fin 2 × Fin n)
    (y : K) (x : Fin n → K) (h : ∀ r, (S r).1 = 0 ∨ (S r).2 ≠ j) :
    (selected j S 0 y x).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero (.inl 0)
  intro r
  rcases h r with h|h <;> simp [selected,row_face,h,RealCluster.ground_eval]

theorem missing_outer (j l : Fin n) (S : Fin 1 ⊕ Fin n → Fin 2 × Fin n)
    (y : K) (x : Fin n → K) (h : ∀ r, (S r).1 ≠ 0 ∨ (S r).2 ≠ l) :
    (selected j S 0 y x).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero (.inr l)
  intro r
  rcases h r with h|h
  · simp [selected,row_face,h,RealCluster.ground_eval]
  · by_cases k : (S r).1 = 0 <;> simp [selected,row_face,h,k,RealCluster.ground_eval]

theorem duplicate (j : Fin n) (S : Fin 1 ⊕ Fin n → Fin 2 × Fin n)
    {r v : Fin 1 ⊕ Fin n} (h : r ≠ v) (hv : S r = S v)
    (y : K) (x : Fin n → K) : (selected j S 0 y x).det = 0 := by
  apply Matrix.det_zero_of_row_eq h
  funext l
  cases l <;> simp [selected,hv]

def standard (j : Fin n) : Fin 1 ⊕ Fin n → Fin 2 × Fin n :=
  Sum.elim (fun _ => (1,j)) (fun i => (0,i))

theorem exact_block (j : Fin n) (y : K) (x : Fin n → K) :
    selected j (standard j) 0 y x =
      Matrix.fromBlocks (Matrix.of (fun _ _ : Fin 1 => cauchy y)) 0 0
        (Matrix.diagonal (fun i => cauchy (x i))) := by
  ext i l
  rcases i with i|i <;> rcases l with l|l
  · simp [selected,standard,row_face,Matrix.fromBlocks,RealCluster.ground_eval,cauchy]
  · simp [selected,standard,row_face,Matrix.fromBlocks,RealCluster.ground_eval]
  · simp [selected,standard,row_face,Matrix.fromBlocks,RealCluster.ground_eval]
  · by_cases h : i = l
    · subst l
      simp [selected,standard,row_face,Matrix.fromBlocks,RealCluster.ground_eval,cauchy]
    · simp [selected,standard,row_face,Matrix.fromBlocks,RealCluster.ground_eval,
        Matrix.diagonal_apply_ne _ h,Pi.single_eq_of_ne h]

theorem exact_det (j : Fin n) (y : K) (x : Fin n → K) :
    (selected j (standard j) 0 y x).det = cauchy y * ∏ i, cauchy (x i) := by
  rw [exact_block,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fin_one,Matrix.det_diagonal]
  rfl

/-- Exact surviving factor for any row permutation. The combinatorial
assignment of a particular CF sector to a permutation is separate. -/
theorem permuted_det (j : Fin n) (π : Equiv.Perm (Fin 1 ⊕ Fin n)) (y : K)
    (x : Fin n → K) :
    (selected j (standard j ∘ π) 0 y x).det =
      (Equiv.Perm.sign π : ℤ) * (cauchy y * ∏ i, cauchy (x i)) := by
  rw [← exact_det j y x]
  exact Matrix.det_permute π (selected j (standard j) 0 y x)

/-- Columns (de,dy,dt); rows (dt,de,d(x_j+e*y)). Outside ground
coordinates add a separate identity block. In this explicit grouped
coordinate order the determinant of the inverse chart is +e. -/
def jac (e y : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0,0,1; 1,0,0; y,e,1]

theorem jac_det (e y : K) : (jac e y).det = e := by
  simp [jac,Matrix.det_fin_three]

theorem jac_with_external (e y : K) (l : ℕ) :
    (Matrix.fromBlocks (jac e y) 0 0 (1 : Matrix (Fin l) (Fin l) K)).det = e := by
  rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one,jac_det]

#print axioms jac_det
#print axioms jac_with_external
#print axioms permuted_det
#print axioms exact_block
#print axioms exact_det
#print axioms duplicate
#print axioms missing_outer
#print axioms row_away
#print axioms row_face
#print axioms killed_row
#print axioms missing_inner
end ManyGrounds

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

