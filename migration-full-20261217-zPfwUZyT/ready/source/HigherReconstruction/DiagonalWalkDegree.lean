import HigherReconstruction.DiagonalWalkCycle
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


namespace Walk
variable {p q r s n : ℤ} {x y z d u₀ v₀ : S} {A : L.Embedding M}
set_option maxHeartbeats 1100000


/-- A genuine Hochschild coboundary. The equality is required on
all composable homogeneous tuples, including empty ones. -/
def Cohomologous (c e : Walk.Cycle L 0) : Prop :=
  ∃ h : TermsAt L (-1), Multilinear h ∧
    ∀ {x y : S} {n : ℤ} (v : Walk L x y) (p : v.deg + (-1) = n),
      c.terms v (n:=n+1) (by omega) - e.terms v (n:=n+1) (by omega) =
      (L.hom x y).d n (h v p) - rhs h v (congrArg (·+1) p)

theorem Cohomologous.head_exact {c e : Walk.Cycle L 0} (p : Cohomologous c e) (x : S) :
    (c.jet.z x).val - (e.jet.z x).val ∈ boundaries (L.hom x x) 0 := by
  obtain ⟨h,_,hh⟩ := p
  have a := hh (n:=-1) (.nil x) rfl
  rw [rhs_empty,sub_zero] at a
  exact (boundary_at (n:=-1) (D:=L.hom x x) _).mpr ⟨_,a.symm⟩

open Terms (Inputs Output)
def mono (L : Table.{u,v,w} k S) (x : S) : ∀ d, Inputs (L.hom x x) d → Walk L x x
  | [],_ => .nil x
  | _::d,v => .cons v.1 (mono L x d v.2)

theorem mono_degree (d : List ℤ) (u : Inputs (L.hom x x) d) :
    (mono L x d u).deg = Terms.wt d := by
  induction d with
  | nil => rfl
  | cons i d ih => rw [mono,deg_cons,ih];rfl

theorem mono_map (A : L.Embedding M) (d : List ℤ) (u : Inputs (L.hom x x) d) :
    (mono L x d u).map A =
      mono M (A.obj x) d (Terms.move (A.arrow.f x x) d u) := by
  induction d with
  | nil => rfl
  | cons i d ih => rw [mono,map_cons,ih];rfl

namespace Cycle
variable (c : Walk.Cycle L 0)
def output (x : S) : Output (L.hom x x) :=
  fun d u => c.terms (mono L x d u) (by rw [mono_degree,add_zero])

theorem empty (x : S) : c.output x [] PUnit.unit = (c.jet.z x).val := rfl

theorem central_positive (z₀ : L.Strict) (x : S) (d : List ℤ) (h : d ≠ [])
    (a : Inputs (L.hom x x) d) : (fromCenter z₀).output x d a = 0 := by
  cases d with
  | nil => exact (h rfl).elim
  | cons _ _ => rfl

theorem restrict_output (q : Total A) (b : Walk.Cycle M 0) (x : S) :
    Terms.Along (A.arrow.f x x) ((restrict q b).output x) (b.output (A.obj x)) := by
  intro d u
  exact (restrict_eq q b (mono L x d u) (by rw [mono_degree,add_zero])).trans
    (term_congr _ (mono_map A _ _))

#print axioms Cohomologous.head_exact
#print axioms central_positive
#print axioms restrict_output
end Cycle
end Walk
end Table
end HigherReconstruction.PointRecovery.Morita
end
