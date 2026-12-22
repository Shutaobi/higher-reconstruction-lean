import HigherReconstruction.QDSigned
import HigherReconstruction.QDExact

/-!
# A local criterion for actual completed h-word deletion

Unsigned first-cut identities imply exactness in every positive
h-count. Passing to continuous duals and finite count elimination
then proves ordinary quasi-isomorphism of the deletion projection.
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

namespace Pieces
variable {P Q : Pieces k}

namespace Cuts
variable (a : Cuts P)

open Edge

structure Merge where
  ml : P.L.V ⊗[k] P.M.V →ₗ[k] P.L.V
  md : P.L.V ⊗[k] P.R.V →ₗ[k] P.D.V
  even : EvenMerge P.L.data P.M.data ml
  first : ∀ x, ml (a.l.f x) = x
  localL : ∀ x y, a.l.f (ml (x⊗ₜ[k]y)) = tailMap ml P.M.V (nest x (a.m.f y))
  localD : ∀ x z, a.d.f (md (x⊗ₜ[k]z)) = tailMap ml P.R.V (nest x (a.r.f z))

namespace Merge
variable {a} (s : Merge a)

def hp : ∀ q, (P.first (q+1)).V →ₗ[k] (P.first q).V
  | 0 => signed P.L.data P.M.data s.ml
  | q+1 => tailMap (hp q) P.M.V

def hw : ∀ q, (P.word (q+1)).V →ₗ[k] (P.word q).V
  | 0 => signed P.L.data P.R.data s.md
  | q+1 => tailMap (s.hp q) P.R.V

theorem odd (q : ℕ) : Odd (P.first (q+1)).data (P.first q).data (s.hp q) := by
  induction q with
  | zero => exact signed_odd s.even
  | succ q ih => exact ih.tail P.M.data

theorem prefix_identity (q : ℕ) :
    ∀ x, s.hp (q+1) ((a.branch (q+1)).e x) + (a.branch q).e (s.hp q x) = x := by
  induction q with
  | zero =>
    exact initiate (f:=Edge.insert a.l) (g:=Edge.insert a.m) (d:=Edge.insert a.l)
      (signed_first (p:=a.l) s.first) (signed_local (p:=a.l) (r:=a.m) s.even s.localL)
  | succ q ih =>
    exact propagate (u:=a.branch q) (v:=a.branch (q+1)) (s.odd q) ih (Edge.insert a.m)

theorem word_identity (q : ℕ) :
    ∀ x, s.hw (q+1) ((a.next (q+1)).e x) + (a.next q).e (s.hw q x) = x := by
  cases q with
  | zero =>
    exact initiate (f:=Edge.insert a.l) (g:=Edge.insert a.r) (d:=Edge.insert a.d)
      (signed_first (p:=a.l) s.first) (signed_local (p:=a.d) (r:=a.r) s.even s.localD)
  | succ q =>
    exact propagate (u:=a.branch q) (v:=a.branch (q+1)) (s.odd q) (s.prefix_identity q)
      (Edge.insert a.r)

include s
theorem inner : a.InnerExact := by
  intro q x hx
  refine ⟨s.hw q x,?_⟩
  have h := s.word_identity q x
  rw [hx,map_zero] at h
  exact (zero_add _).symm.trans h

theorem quasi : QuasiIso a.project := a.deletion s.inner

#print axioms quasi
#print axioms word_identity
end Merge
end Cuts
end Pieces
end HigherReconstruction.PCDual

