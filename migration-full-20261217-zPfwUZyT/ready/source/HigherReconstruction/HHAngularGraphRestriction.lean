import HigherReconstruction.HHAngularGraphOrdinary
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)
namespace Ordinary
variable {d : ℤ} {p : Pair} {x : Exterior k I}
variable {F G F' G' : Arrays P} {R T : Grid.Table P} {o : Weight.Labels I}
    {js ks : List (Key I)} {w : List (E P)} {n : ℕ}

theorem Keys.all {j : Fin n → Key I} (h : ∀ i,0 ≤ (j i).r) : Keys (List.ofFn j) := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact h i

theorem Same.inner (e : Same R T) (h : Keys js) (g : Keys ks) (o : Weight.Labels I) :
    Equal (Motion.incoming R o js ks) (Motion.incoming T o js ks) := by
  match js with
  | [] | [_] | _::_::_::_ => exact fun _ _ => rfl
  | [i,j] =>
    intro w hw
    rw [Motion.incoming,Motion.incoming,Finset.sum_apply,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro t ht
    have a : Keys (t::ks) := by
      rw [Keys,List.forall_mem_cons]
      exact ⟨by rw [pair_tag o i j t ht];exact add_nonneg (h i (by simp)) (h j (by simp)),g⟩
    rw [Pi.smul_apply,Pi.smul_apply,e _ a w hw]

theorem Same.source (e : Same R T) (o : Weight.Labels I) (j : Fin n → Key I)
    (s : ∀ i,0 ≤ (j i).r) : Equal (sourceBoundary R o j) (sourceBoundary T o j) := by
  intro w hw
  rw [sourceBoundary,sourceBoundary,Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [Pi.smul_apply,Pi.smul_apply,e.inner (Keys.sub s l) (Keys.sub s lᶜ) o w hw]

theorem Same.outer (e : Same R T) (r : ClosedTable R) (h : Keys js) (g : Keys ks) :
    Equal (Grid.outside R js ks) (Grid.outside T js ks) := by
  intro w hw
  rw [Grid.outside,Grid.outside,Pi.smul_apply,Pi.smul_apply]
  exact congrArg (_ • ·) ((e js h).bracket _ _ (e ks g) (r js h) (r ks g) w hw)

theorem Same.target (e : Same R T) (r : ClosedTable R) (j : Fin n → Key I)
    (s : ∀ i,0 ≤ (j i).r) : Equal (Grid.LHS R j) (Grid.LHS T j) := by
  intro w hw
  simp only [Grid.LHS,Pi.add_apply,Pi.smul_apply,Finset.sum_apply]
  rw [(e _ (Keys.all s)).differential _ (r _ (Keys.all s)) w hw]
  congr 2
  apply Finset.sum_congr rfl
  intro l _
  rw [e.outer r (Keys.sub s l) (Keys.sub s lᶜ) w hw]

/-- Literal restriction by zero, cutting both the inputs and outputs.
No Laurent row is inspected at any excluded slot. -/
def cut (R : Grid.Table P) : Grid.Table P := fun js w =>
  if Keys js ∧ Grounded w then Finsupp.filter (fun z => 0 ≤ z.2) (R js w) else 0

theorem ClosedTable.cut (r : ClosedTable R) : Same R (Ordinary.cut R) := by
  intro js hj w hw
  rw [Ordinary.cut,if_pos ⟨hj,hw⟩]
  ext z
  rw [Finsupp.filter_apply]
  split
  · rfl
  next h => exact Finsupp.notMem_support_iff.mp (fun a => h (r js hj w hw z a))

variable [LinearOrder K] (C : Charts K P)

def Test : Prop :=
  ∀ {n : ℕ} (j : Fin n → Key I), (∀ i,0 ≤ (j i).r) → ∀ w : List (E P),
    Grounded w → Grid.LHS (cut C.map) j w = sourceBoundary (cut C.map) C.labels j w

theorem test_iff : Test C ↔ C.PolynomialIdentity := by
  have a := closed C
  have e := a.cut
  constructor
  · intro h n j s w hw
    rw [e.target a j s w hw,e.source C.labels j s w hw]
    exact h j s w hw
  intro h n j s w hw
  rw [← e.target a j s w hw,← e.source C.labels j s w hw]
  exact h j s w hw

#print axioms Same.inner
#print axioms Same.source
#print axioms Same.outer
#print axioms Same.target
#print axioms ClosedTable.cut
#print axioms test_iff
end Ordinary
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
