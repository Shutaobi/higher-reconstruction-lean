import HigherReconstruction.DiagonalAmbientDerivativeWalkSupport

/-! # Binary cancellation for the literal ambient corrected derivative

The only nonzero faces at arity two are multiplication of the unary
coefficient by the two end arrows and coefficient differentiation of
the composed bar slot.  These cancel by the actual rectangular Leibniz
rule, not a bracket or cohomology hypothesis. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper DiagonalRight DiagonalWeights DiagonalEnriched
  FormalDiagonalHessian FormalSeriesPartial DiagonalPowerBoxes
open Table (Walk)
open Table.Walk

universe u v w
variable {k : Type u} [Field k] {I : Type v} [DecidableEq I] {F : P k I}
  {S : Type w} (probe : S → Probe (R k I) (PointRecovery.curvature F))
  (j : I) {x y z : S} {p q n : ℤ}
local notation "L" => (model (algebraMap k (R k I)) probe)
local notation "f" => (chartCorrectedTerms probe j)
local notation "ρ" => (differentiate (coordDeriv (R:=k) j))
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

private theorem chartCorrectedTerms_two (a : (Table.hom L y z).X p) (b : (Table.hom L x y).X q)
    (e : (Walk.cons a (Walk.cons b (.nil x))).deg+1=n) :
    f (.cons a (.cons b (.nil x))) e = 0 := rfl

/-- Calculate the actual Walk RHS for the two-letter input a,b.
The inside faces see length two; the remaining signed sum is precisely
the mixed Leibniz discrepancy. -/
theorem chartCorrected_rhs_two (a : (Table.hom L y z).X p) (b : (Table.hom L x y).X q)
    (e : (Walk.cons a (Walk.cons b (.nil x))).deg+1+1=p+q) :
    rhs f (.cons a (.cons b (.nil x))) e = 0 := by
  have hR {s : ℤ} (h : (Walk.cons b (.nil x)).deg+1=s) (g : p+s=p+q) :
      Table.m L g a (f (.cons b (.nil x)) h) = Table.m L rfl a (ρ b) := by
    have e₀ : s=q := by rw [deg_cons,deg_nil] at h; omega
    cases e₀
    exact congrArg (fun t => Table.m L rfl a t)
      (chartCorrectedTerms_one probe j b (by
        simp only [deg_cons,deg_nil]
        omega))
  have hL {s : ℤ} (h : (Walk.cons a (.nil y)).deg+1=s) (g : s+q=p+q) :
      Table.m L g (f (.cons a (.nil y)) h) b = Table.m L rfl (ρ a) b := by
    have e₀ : s=p := by rw [deg_cons,deg_nil] at h; omega
    cases e₀
    exact congrArg (fun t => Table.m L rfl t b)
      (chartCorrectedTerms_one probe j a (by
        simp only [deg_cons,deg_nil]
        omega))
  have h₀ : 1+(p-1)=p := by omega
  have h₁ : p-1+1=p := by omega
  rw [rhs,front_cons,scan_cons,following_cons,scan_cons,following_nil,scan_nil]
  simp only [Table.Walk.inside,collapse,finalFace,Table.Walk.Slot,append_nil,append_cons,
    chartCorrectedTerms_two,chartCorrectedTerms_one,hR,hL,deg_cons,deg_nil,
    zero_add,add_zero,one_mul,h₀,h₁,twist_zero,neg_zero]
  change twist (p-1) (op rfl a (ρ b)) +
    (twist p (ρ (op rfl a b)) + -twist p (op rfl (ρ a) b)) = 0
  have hp (c : Ar (probe x) (probe z) (p+q)) :
      twist (p-1) c = -twist p c := by
    have h := twist_succ (p-1) c
    rw [h₁] at h
    rw [h,neg_neg]
  have ha (c d : Ar (probe x) (probe z) (p+q)) :
      twist p (c+d) = twist p c + twist p d := by
    unfold twist
    split <;> abel
  rw [hp,differentiate_comp,ha]
  abel

theorem chartCorrected_closed_two (a : (Table.hom L y z).X p) (b : (Table.hom L x y).X q)
    (e : (Walk.cons a (Walk.cons b (.nil x))).deg+1=p+q-1) :
    (Table.hom L x z).d (p+q-1) (f (.cons a (.cons b (.nil x))) e) =
      rhs f (.cons a (.cons b (.nil x))) (congrArg (·+1) e) := by
  have s : p+q-1+1=p+q := by omega
  rw [chartCorrectedTerms_two,map_zero]
  -- The RHS value is computed at p+q; transport only the degree index.
  have eqn : ∀ {m : ℤ}, m=p+q →
      ∀ h : (Walk.cons a (Walk.cons b (.nil x))).deg+1+1=m,
      rhs f (.cons a (.cons b (.nil x))) h = 0 := by
    intro m hm h
    subst m
    exact chartCorrected_rhs_two probe j a b h
  exact (eqn s _).symm

/-- The closure equation on every literal word; slot multilinearity
is deliberately a separate obligation before constructing a Cycle. -/
theorem chartCorrected_closed (h : coordDeriv (R:=k) j F = 0) :
    Closed f := by
  intro x y n u e
  cases u with
  | nil =>
    have hn : n=1 := by rw [deg_nil] at e; omega
    subst n
    exact chartCorrected_closed_zero probe j h _
  | @cons a₀ a₁ p a u =>
    cases u with
    | nil =>
      have hn : n=p := by rw [deg_cons,deg_nil] at e; omega
      cases hn
      exact chartCorrected_closed_one probe j a (by
        simp only [deg_cons,deg_nil]
        omega)
    | @cons b₀ b₁ q b u =>
      cases u with
      | nil =>
        have hn : n=p+q-1 := by rw [deg_cons,deg_cons,deg_nil] at e; omega
        cases hn
        exact chartCorrected_closed_two probe j a b (by
          simp only [deg_cons,deg_nil]
          omega)
      | cons c u =>
        exact chartCorrected_closed_many probe j _ e (by simp only [arity_cons]; omega)

#print axioms chartCorrected_rhs_two
#print axioms chartCorrected_closed_two
#print axioms chartCorrected_closed

end HigherReconstruction.PointRecovery.Morita.Z2
end
