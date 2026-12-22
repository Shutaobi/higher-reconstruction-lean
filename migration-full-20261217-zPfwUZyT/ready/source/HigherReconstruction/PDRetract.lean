import HigherReconstruction.PDCone

/-!
# Discrete homotopy inverse, forced by the ordinary dual quasi-isomorphism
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

namespace Arrow

structure Retract (F : Arrow A B) (G : Arrow B A) where
  H : Module.End k V
  graded : ∀ {n x}, x ∈ A.C n → H x ∈ A.C (n+1)
  hom : ∀ x, A.d (H x) + H (A.d x) + G.f (F.f x) = x

structure Equiv (F : Arrow A B) where
  inv : Arrow B A
  left : Retract F inv
  right : Retract inv F

variable (F : Arrow A B)

theorem equiv_of_cone (K : F.testCone.Contraction) : Nonempty F.Equiv := by
  let a : Module.End k W := (LinearMap.fst k W V).comp (K.H.comp (LinearMap.inl k W V))
  let b : W →ₗ[k] V := (LinearMap.snd k W V).comp (K.H.comp (LinearMap.inl k W V))
  let e : Module.End k V := (LinearMap.snd k W V).comp (K.H.comp (LinearMap.inr k W V))
  have kw (w : W) :
      (-B.d (a w) - F.f (b w)) + a (-B.d w) = w ∧ A.d (b w) + b (-B.d w) = 0 := by
    have p := K.hom (w,0)
    change F.coneD (K.H (w,0)) + K.H (F.coneD (w,0)) = (w,0) at p
    rw [F.coneD_apply w 0,map_zero,map_zero,sub_zero] at p
    exact ⟨congrArg Prod.fst p,congrArg Prod.snd p⟩
  have kv (v : V) : A.d (e v) + (b (-F.f v) + e (A.d v)) = v := by
    have p := K.hom (0,v)
    change F.coneD (K.H (0,v)) + K.H (F.coneD (0,v)) = (0,v) at p
    rw [F.coneD_apply 0 v,map_zero,neg_zero,zero_sub,
      show (-F.f v,A.d v) = (-F.f v,(0:V))+((0:W),A.d v) by simp,map_add] at p
    exact congrArg Prod.snd p
  have gradedW (n : ℤ) (w : W) (hw : w ∈ B.C n) : a w ∈ B.C (n+1) ∧ b w ∈ A.C n := by
    have hz : (w,(0:V)) ∈ F.testCone.C (n-1) :=
      ⟨by simpa using hw,(A.C _).zero_mem⟩
    have h := K.graded hz
    rw [sub_add_cancel] at h
    exact ⟨h.1,h.2⟩
  let G : Arrow B A := {
    f := -b
    graded := fun {n w} hw => (A.C n).neg_mem (gradedW _ w hw).2
    comm := by
      intro w
      change -b (B.d w) = A.d (-b w)
      have r := (kw w).2
      rw [map_neg, ← sub_eq_add_neg, sub_eq_zero] at r
      rw [map_neg,r] }
  refine ⟨⟨G, ⟨e,?_,?_⟩, ⟨-a,?_,?_⟩⟩⟩
  · intro n v hv
    exact (K.graded (show ((0:W),v) ∈ F.testCone.C n from ⟨(B.C _).zero_mem,hv⟩)).2
  · intro v
    change A.d (e v) + e (A.d v) + -b (F.f v) = v
    have p := kv v
    rw [map_neg] at p
    exact Eq.trans (by abel) p
  · intro n w hw
    exact (B.C _).neg_mem (gradedW n w hw).1
  · intro w
    change B.d (-a w) + -a (B.d w) + F.f (-b w) = w
    have p := (kw w).1
    rw [map_neg] at p
    rw [map_neg,map_neg]
    exact Eq.trans (by abel) p

theorem equiv_of_good (h : F.Good) : Nonempty F.Equiv := by
  obtain ⟨K⟩ := F.cone_contract h
  exact F.equiv_of_cone K

#print axioms equiv_of_good
end Arrow
end HigherReconstruction.PCDual

