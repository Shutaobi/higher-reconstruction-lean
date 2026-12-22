import HigherReconstruction.OGMap
import HigherReconstruction.OGModels

/-!
# The actual §6.2 and §6.3 arrows are ordinary unital dg maps

The arrows here carry genuine algebra homomorphisms. The target is
the restriction to finite sums of homogeneous pieces, not to a finite
number of path coefficients in each such piece.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {A : Discrete k V} {B : Discrete k W} {C : Discrete k X}

namespace Ordinary
variable {G : Grading k V} {H : Grading k W}

variable {D : Pointed A}

theorem restrict_surj (F : Chain G H)
    (h : ∀ n x, x∈H.C n → ∃ y ∈ G.C n, F.f y=x) :
    Function.Surjective (restrict F).f := by
  have hs : span H ≤ (span G).map F.f := by
    apply iSup_le;intro n x hx
    obtain ⟨y,hy,he⟩ := h n x hx
    exact ⟨y,contains G n hy,he⟩
  intro x
  obtain ⟨y,hy,he⟩ := hs x.property
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

def embed (u : D.UnitAt) : DG.Map (coefficient u).dg (words u).dg :=
  (coefficient u).ordinaryMap (words u) D.base rfl (fun x y => (D.base_mul x y).symm)

theorem one_eq (u v : D.UnitAt) : u.one = v.one := (v.right u.one).symm.trans (u.left v.one)

theorem lifts_eq (u v : D.UnitAt) : u.lift = v.lift := congrArg D.base.f (one_eq u v)

open HigherReconstruction.CompletedQuotient
namespace Surviving
variable {I J : Type u} {q : GradedQuiver I J} {e : I}
  (M : Path.Model q e D) (u : D.UnitAt)

def projection : DG.Arrow (words u).dg (deleted M).dg :=
  (words u).ordinaryArrow (deleted M) M.project
    ((congrArg M.project.f (lifts_eq u M.unital)).trans M.project_unit)
    M.project_mul M.project_quasi

theorem onto : Function.Surjective (projection M u).alg :=
  restrict_surj M.project (fun _ _ hx => M.project_onto_degree hx)

def actualH : (words u).dg.T := ⟨D.h,contains D.bar (-1) D.h_grade⟩
def actualE : (words u).dg.T :=
  ⟨D.eWord,contains D.bar 0 (D.base.graded D.a.grade)⟩

theorem dh : (words u).dg.gr.d (actualH u) = actualE u := Subtype.ext D.dh

theorem sends_h : (projection M u).alg (actualH u) = 0 := Subtype.ext M.h_zero

theorem sends_e : (projection M u).alg (actualE u) = 0 := Subtype.ext M.vertex_zero

theorem values (x : (words u).dg.T) (p : q.Miss e) :
    ((projection M u).alg x).val p = x.val 0 (M.b p.val) := M.project_coeff _ _

#print axioms projection
#print axioms sends_h
#print axioms onto
end Surviving

namespace Change
variable {R : AlgebraData A} {S : AlgebraData B}
  (t : R.Hom S) (u : S.pointed.UnitAt) (v : R.pointed.UnitAt)
  (hu : t.f.f u.one = v.one) (hq : QuasiIso t.f)

def source (hu : t.f.f u.one = v.one) (hq : QuasiIso t.f) :
    DG.Arrow (coefficient u).dg (coefficient v).dg :=
  (coefficient u).ordinaryArrow (coefficient v) t.f hu
    (fun x y => by
      change t.f.f (S.pointed.mul x y) = R.pointed.mul (t.f.f x) (t.f.f y)
      rw [S.mul_eq,R.mul_eq,t.mult]) hq

def induced (hu : t.f.f u.one = v.one) (hq : QuasiIso t.f) :
    DG.Arrow (words u).dg (words v).dg :=
  (words u).ordinaryArrow (words v) t.induced (t.unit_compat u v hu)
    t.preserves_product (t.completed_h_invariance hq)

theorem on_h :
    (induced t u v hu hq).alg (Surviving.actualH u) = Surviving.actualH v := Subtype.ext t.h_compat

theorem on_base (x : (coefficient u).dg.T) :
    (induced t u v hu hq).alg ((embed u).alg x) =
      (embed v).alg ((source t u v hu hq).alg x) := Subtype.ext (t.base_compat x.val)

#print axioms induced
#print axioms on_h
#print axioms on_base
end Change
end Ordinary
end HigherReconstruction.PCDual
