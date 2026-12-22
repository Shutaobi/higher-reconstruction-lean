import HigherReconstruction.PDCorner

/-!
# Homotopy equivalence descends to commuting idempotent ranges

The inverse need not commute with the projectors. It is compressed,
as are the homotopies, and only the forward map is required to
commute with them.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

namespace Idem

theorem of_continuous (P : Chain A.pc A.pc)
    (hc : @Continuous _ _ (weak k V) (weak k V) P.f)
    (hp : ∀ x, P.f (P.f x) = P.f x) : ∃ e : Idem A, e.toArrow.pc = P := by
  obtain ⟨p,rfl⟩ := discrete_of_continuous P hc
  refine ⟨⟨p,?_⟩,rfl⟩
  intro x; apply separated (k:=k)
  intro l;exact LinearMap.congr_fun (hp l) x

variable (P : Idem A) (Q : Idem B) (F : Arrow A B)

def corner : Arrow P.range Q.range := Q.onto.comp (F.comp P.into)

theorem corner_apply (x : P.R) : (P.corner Q F).f x = Q.onto.f (F.f x.val) := rfl

def Commutes : Prop := ∀ x, F.f (P.f x) = Q.f (F.f x)

theorem commutes_of_pc (h : ∀ l, P.toArrow.pc.f (F.pc.f l) = F.pc.f (Q.toArrow.pc.f l)) :
    P.Commutes Q F := by
  intro x;apply separated (k:=k);intro l
  exact LinearMap.congr_fun (h l) x

theorem corner_val (h : P.Commutes Q F) (x : P.R) :
    ((P.corner Q F).f x).val = F.f x.val := by
  change Q.f (F.f x.val) = _
  rw [←h, P.onR]

theorem dual_square (h : P.Commutes Q F) (l : Dual k Q.R) :
    P.onto.pc.f ((P.corner Q F).pc.f l) = F.pc.f (Q.onto.pc.f l) := by
  ext x
  rw [Arrow.pc_apply, Arrow.pc_apply, Arrow.pc_apply, Arrow.pc_apply]
  exact congrArg l (Subtype.ext ((P.corner_val Q F h _).trans (h x)))

variable {P Q F}

def projectH (P : Idem A) (H : Module.End k V) : Module.End k P.R :=
  P.onto.f.comp (H.comp P.into.f)

theorem projectH_hom (P : Idem A) {H T : Module.End k V}
    (hh : ∀ x, A.d (H x) + H (A.d x) + T x = x)
    (x : P.R) :
    P.range.d (P.projectH H x) + P.projectH H (P.range.d x) + P.onto.f (T x.val) = x := by
  change P.range.d (P.onto.f (H (P.into.f x))) +
    P.onto.f (H (P.into.f (P.range.d x))) + P.onto.f (T (P.into.f x)) = x
  rw [← P.onto.comm,P.into.comm,← map_add,← map_add,hh,P.onto_into]

theorem projectH_grade (P : Idem A) {H : Module.End k V}
    (hh : ∀ {n x}, x ∈ A.C n → H x ∈ A.C (n+1))
    {n : ℤ} {x : P.R} (hx : x ∈ P.range.C n) :
    P.projectH H x ∈ P.range.C (n+1) :=
  P.onto.graded (hh (P.into.graded hx))

def restrictEquiv (h : P.Commutes Q F) (e : F.Equiv) : (P.corner Q F).Equiv where
  inv := Q.corner P e.inv
  left := {
    H := P.projectH e.left.H
    graded := P.projectH_grade e.left.graded
    hom := by
      intro x
      rw [corner_apply Q P e.inv, P.corner_val Q F h]
      exact P.projectH_hom (T:=e.inv.f.comp F.f) e.left.hom x }
  right := {
    H := Q.projectH e.right.H
    graded := Q.projectH_grade e.right.graded
    hom := by
      intro y
      have eq : (P.corner Q F).f ((Q.corner P e.inv).f y) = Q.onto.f (F.f (e.inv.f y.val)) := by
        apply Subtype.ext
        rw [P.corner_val Q F h]
        exact h _
      rw [eq]
      exact Q.projectH_hom (T:=F.f.comp e.inv.f) e.right.hom y }

theorem good (h : P.Commutes Q F) (hq : F.Good) : (P.corner Q F).Good := by
  obtain ⟨e⟩ := F.equiv_of_good hq
  exact (restrictEquiv h e).good

#print axioms good
#print axioms of_continuous
#print axioms dual_square
end Idem
end HigherReconstruction.PCDual

