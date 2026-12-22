import HigherReconstruction.QDMerge

/-!
# Reducing all word exactness to first-visit operations on the original coalgebra

m joins an initial first-hit path to a suffix starting at e, returning
zero otherwise. The right projection of a path tests its endpoint,
the left one its initial vertex. All four identities below will be
verified directly in the ordinary path basis.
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

variable {X Y T : Type u}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

variable {D : Discrete k X} {E : Discrete k Y} {L : Discrete k T}

namespace Pointed
variable (D : Pointed A)

structure Gate where
  m : V ⊗[k] V →ₗ[k] V
  even : Edge.EvenMerge A A m
  left : ∀ x y, m (D.de.f x⊗ₜ[k]y) = m (x⊗ₜ[k]y)
  right : ∀ x y, m (x⊗ₜ[k]D.ede.f y) = D.de.f (m (x⊗ₜ[k]y))
  first : ∀ x, D.de.f (m (D.p.f x)) = D.de.f x
  localCut : ∀ x y, tailMap D.de.f V (D.p.f (m (x⊗ₜ[k]y))) =
    tailMap D.de.f V (tailMap m V (nest x (D.p.f y)))

namespace Gate
variable {D} (s : Gate D)

def ml : D.l.U.V ⊗[k] D.m.U.V →ₗ[k] D.l.U.V :=
  D.l.proj.f.comp (s.m.comp (TensorProduct.map D.l.inc.f D.m.inc.f))

def md : D.l.U.V ⊗[k] D.r.U.V →ₗ[k] V :=
  s.m.comp (TensorProduct.map D.l.inc.f D.r.inc.f)

theorem proj_id (x : V) : D.l.proj.f (D.de.f x) = D.l.proj.f x :=
  Subtype.ext (D.de.idem x)

theorem ml_pure (x y : V) :
    s.ml (D.l.proj.f x⊗ₜ[k]D.m.proj.f y) = D.l.proj.f (s.m (x⊗ₜ[k]y)) := by
  rw [ml,LinearMap.comp_apply,LinearMap.comp_apply,TensorProduct.map_tmul]
  change D.l.proj.f (s.m (D.de.f x⊗ₜ[k]D.ede.f y)) = _
  rw [s.left,s.right,proj_id]

theorem ml_val (x : D.l.U.V) (y : D.m.U.V) :
    D.l.inc.f (s.ml (x⊗ₜ[k]y)) = s.m (D.l.inc.f x⊗ₜ[k]D.m.inc.f y) := by
  rw [ml,LinearMap.comp_apply,LinearMap.comp_apply,TensorProduct.map_tmul]
  change D.de.f (s.m (D.l.inc.f x⊗ₜ[k]D.m.inc.f y)) = _
  rw [←s.right,show D.ede.f (D.m.inc.f y) = D.m.inc.f y from D.ede.onR y]

theorem md_val (x : D.l.U.V) (y : D.r.U.V) :
    s.md (x⊗ₜ[k]y) = s.m (D.l.inc.f x⊗ₜ[k]D.r.inc.f y) := by
  rw [md,LinearMap.comp_apply,TensorProduct.map_tmul]

theorem even_ml : Edge.EvenMerge D.l.U.data D.m.U.data s.ml := by
  intro x y
  have inj : Function.Injective D.l.inc.f := Subtype.val_injective
  apply inj
  rw [ml_val,D.l.inc.sign_comm,D.m.inc.sign_comm,s.even _ _,D.l.inc.sign_comm,ml_val]

theorem ml_proj (z : V ⊗[k] V) :
    s.ml (TensorProduct.map D.l.proj.f D.m.proj.f z) = D.l.proj.f (s.m z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul x y => rw [TensorProduct.map_tmul,s.ml_pure]

theorem ml_first (x : D.l.U.V) : s.ml (D.cuts.l.f x) = x := by
  change s.ml (TensorProduct.map D.l.proj.f D.m.proj.f (D.p.f (D.l.inc.f x))) = x
  rw [s.ml_proj]
  apply Subtype.ext
  exact (s.first _).trans (D.de.onR x)

theorem projected (Y : Slot A) (z : V ⊗[k] V) :
    TensorProduct.map D.l.proj.f Y.proj.f (tailMap D.de.f V z) =
      TensorProduct.map D.l.proj.f Y.proj.f z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul x y => rw [tail_pure,TensorProduct.map_tmul,TensorProduct.map_tmul,proj_id]

theorem proj_nest (Y : Slot A) (x : D.l.U.V) (z : V ⊗[k] V) :
    TensorProduct.map D.l.proj.f Y.proj.f (tailMap s.m V (nest (D.l.inc.f x) z)) =
      tailMap s.ml Y.U.V (nest x (TensorProduct.map D.m.proj.f Y.proj.f z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul y z =>
    have h := s.ml_pure (D.l.inc.f x) y
    rw [D.l.retr] at h
    rw [nest_pure,tail_pure,TensorProduct.map_tmul,TensorProduct.map_tmul,nest_pure,
      tail_pure,h]

theorem local_proj (Y : Slot A) (x : D.l.U.V) (y : Y.U.V) :
    TensorProduct.map D.l.proj.f Y.proj.f
      (D.p.f (s.m (D.l.inc.f x⊗ₜ[k]Y.inc.f y))) =
      tailMap s.ml Y.U.V (nest x (TensorProduct.map D.m.proj.f Y.proj.f
        (D.p.f (Y.inc.f y)))) := by
  rw [← projected Y,s.localCut,projected,s.proj_nest]

def merge : D.cuts.Merge where
  ml := s.ml
  md := s.md
  even := s.even_ml
  first := s.ml_first
  localL := by
    intro x y
    change TensorProduct.map D.l.proj.f D.m.proj.f
      (D.p.f (D.l.inc.f (s.ml (x⊗ₜ[k]y)))) = _
    rw [s.ml_val]
    exact s.local_proj D.m x y
  localD := by
    intro x y
    exact (congrArg D.cuts.d.f (s.md_val x y)).trans (s.local_proj D.r x y)

include s
theorem quasi : QuasiIso D.cuts.project := s.merge.quasi

#print axioms quasi
end Gate
end Pointed
end HigherReconstruction.PCDual

