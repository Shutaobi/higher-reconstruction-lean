import HigherReconstruction.AbsoluteLiftIndependent

/-!
# Independent cup check at the resolution-cell level

The target normal forms have two divided indices, and η on the left,
right, both or neither. In the tensor differential the coefficients are
grouped by a₁=e_L−e_M, a₂=e_M−e_R, b₁=u_L−u_M, b₂=u_M−u_R. This
is a free-cell check, not a comparison map with the bar resolution.
Signs: a₂ moves past the first cell with the same sign as the tensor
differential, so these cancel. The b₂ coefficient instead retains the
minus sign when the first cell contains η.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture
open Finsupp PowerSeries
universe u
variable {k : Type u} [Field k]

abbrev Grid (k : Type u) [Zero k] := (ℕ × ℕ) →₀ k
abbrev FourCells (k : Type u) [Zero k] := Grid k × Grid k × Grid k × Grid k
abbrev TwoCells (k : Type u) [Zero k] := Jets k × Jets k

def leftG : Grid k →ₗ[k] Grid k :=
  lcomapDomain (fun p : ℕ × ℕ => (p.1+1,p.2)) (by
    rintro ⟨i,j⟩ ⟨m,n⟩; simp)
def rightG : Grid k →ₗ[k] Grid k :=
  lcomapDomain (fun p : ℕ × ℕ => (p.1,p.2+1)) (by
    rintro ⟨i,j⟩ ⟨m,n⟩; simp)

theorem leftG_apply (x : Grid k) (p : ℕ × ℕ) : leftG x p = x (p.1+1,p.2) := rfl
theorem rightG_apply (x : Grid k) (p : ℕ × ℕ) : rightG x p = x (p.1,p.2+1) := rfl

@[simp] theorem leftG_first (j : ℕ) (c : k) : leftG (single (0,j) c) = 0 := by
  ext p; simp [leftG_apply]
@[simp] theorem rightG_first (i : ℕ) (c : k) : rightG (single (i,0) c) = 0 := by
  ext p; simp [rightG_apply]
@[simp] theorem leftG_single (i j : ℕ) (c : k) :
    leftG (single (i+1,j) c) = single (i,j) c := by
  ext ⟨a,b⟩; simp [leftG_apply,single_apply]
@[simp] theorem rightG_single (i j : ℕ) (c : k) :
    rightG (single (i,j+1) c) = single (i,j) c := by
  ext ⟨a,b⟩; simp [rightG_apply,single_apply]

def splitGrid : Jets k →ₗ[k] Grid k :=
  Finsupp.lsum k (fun n : ℕ => ∑ p ∈ Finset.antidiagonal n, lsingle p)

theorem splitGrid_single (n : ℕ) (c : k) :
    splitGrid (single n c) = ∑ p ∈ Finset.antidiagonal n, single p c := by
  rw [splitGrid,lsum_single]; simp [LinearMap.sum_apply]

theorem leftG_split (x : Jets k) : leftG (splitGrid x) = splitGrid (lower k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | single n c =>
    cases n with
    | zero => simp [splitGrid_single]
    | succ n =>
      rw [lower_single_succ,splitGrid_single,Finset.Nat.sum_antidiagonal_succ,splitGrid_single]
      simp [map_sum]

theorem rightG_split (x : Jets k) : rightG (splitGrid x) = splitGrid (lower k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add,h,h']
  | single n c =>
    cases n with
    | zero => simp [splitGrid_single]
    | succ n =>
      rw [lower_single_succ,splitGrid_single,Finset.Nat.sum_antidiagonal_succ',splitGrid_single]
      simp [map_sum]

/-- Δpₙ = ∑ pᵢ⊗pⱼ and Δηpₙ = ∑ ηpᵢ⊗pⱼ + pᵢ⊗ηpⱼ. -/
def splitCells (x : TwoCells k) : FourCells k :=
  (splitGrid x.1,splitGrid x.2,splitGrid x.2,0)

def applyFour (f : Grid k →ₗ[k] Grid k) (x : FourCells k) : FourCells k :=
  (f x.1,f x.2.1,f x.2.2.1,f x.2.2.2)

def tensorD (x : FourCells k) : FourCells k × FourCells k × FourCells k × FourCells k :=
  (applyFour leftG x,applyFour rightG x,(x.2.1,0,x.2.2.2,0),(x.2.2.1,-x.2.2.2,0,0))

def sourceA (x : TwoCells k) : TwoCells k := (lower k x.1,lower k x.2)
def sourceB (x : TwoCells k) : TwoCells k := (x.2,0)

/-- Original differential on the two free columns, before splitting a,b. -/
theorem source_actions (x : TwoCells k) :
    d 0 (vp (include0 x.1)) + d 1 (vh (include0 x.2)) =
      shiftA 0 (vp (include0 (sourceA x).1)) +
      shiftA 1 (vh (include0 (sourceA x).2)) +
      (shiftS (vp (include0 (sourceB x).1)) - vp (include0 (sourceB x).1)) := by
  have hl (u : Jets k) : lower k (include0 u) = include0 (lower k u) := Finsupp.ext fun _ => rfl
  simp [d,d₀_apply,vp_apply,vh_apply,shiftA,shiftA₀_apply,shiftS_apply,sourceA,sourceB,B_eq,hl]

/-- The chain equation on the two types of free generators, coefficient by coefficient.
The original differences are a=a₁+a₂ and b=b₁+b₂. -/
theorem split_chain_cells (x : TwoCells k) :
    tensorD (splitCells x) =
    (splitCells (sourceA x),splitCells (sourceA x),splitCells (sourceB x),splitCells (sourceB x)) := by
  simp [tensorD,applyFour,splitCells,sourceA,sourceB,leftG_split,rightG_split]

def pairGrid (a b : PowerSeries k) : Grid k →ₗ[k] k :=
  Finsupp.linearCombination k (fun p => coeff p.1 a * coeff p.2 b)

theorem pairGrid_split (a b : PowerSeries k) (n : ℕ) :
    pairGrid a b (splitGrid (single n 1)) = coeff n (a*b) := by
  simp [pairGrid,splitGrid_single,map_sum,coeff_mul]

/-- On two degree-zero cochains the ηη term vanishes because e²=0. -/
def cupEval (a b c f : PowerSeries k) (x : FourCells k) : k :=
  pairGrid a c x.1 + pairGrid b c x.2.1 + pairGrid a f x.2.2.1

def cupSeries (a b c f : PowerSeries k) : PowerSeries k × PowerSeries k :=
  (PowerSeries.mk (fun n => cupEval a b c f (splitCells (single n 1,0))),
   PowerSeries.mk (fun n => cupEval a b c f (splitCells (0,single n 1))))

theorem cup_product (a b c f : PowerSeries k) :
    cupSeries a b c f = (a*c,a*f+b*c) := by
  apply Prod.ext <;> apply PowerSeries.ext <;> intro n <;>
    simp [cupSeries,cupEval,splitCells,pairGrid_split,add_comm]

theorem cup_yoneda (g f : AbsoluteH0 k) :
    cupSeries (absoluteH0Equiv k g).1 (absoluteH0Equiv k g).2
      (absoluteH0Equiv k f).1 (absoluteH0Equiv k f).2 = absoluteH0Equiv k (yoneda g f) :=
  (cup_product _ _ _ _).trans (yoneda_coordinates g f).symm

#print axioms source_actions
#print axioms split_chain_cells
#print axioms cup_product
#print axioms cup_yoneda
end HigherReconstruction.AbsoluteFixture
