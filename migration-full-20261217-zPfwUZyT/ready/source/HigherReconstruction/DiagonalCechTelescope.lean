import HigherReconstruction.DiagonalCechSum

/-!
# Explicit telescope model of the sequential homotopy colimit

The underlying graded module uses direct sums, not products. Projection
from Cone(1−shift) to the actual colimit is surjective with acyclic kernel.
-/

namespace HigherReconstruction.DiagonalCech
noncomputable section
open DiagonalTower
universe u v
variable {Λ : Type u} [CommRing Λ] {E : Cochain.{u,v} Λ}
namespace Seq
variable (T : Seq.{u,v} Λ)

def sumD (n : ℤ) : T.DS n →ₗ[Λ] T.DS (n+1) :=
  DirectSum.toModule _ _ _ fun i => (T.ins (n+1) i).comp ((T.stage i).d n)

theorem sumD_ins (n : ℤ) (i : ℕ) (x : T.part n i) :
    T.sumD n (T.ins n i x) = T.ins (n+1) i ((T.stage i).d n x) := by
  rw [sumD,ins,DirectSum.toModule_lof]
  rfl

theorem sumD_sq (n : ℤ) (x : T.DS n) : T.sumD (n+1) (T.sumD n x) = 0 := by
  refine T.ds_induction (fun x => T.sumD (n+1) (T.sumD n x) = 0) x ?_ ?_ ?_
  · dsimp only; rw [map_zero,map_zero]
  · intro i y
    rw [sumD_ins,sumD_ins,(T.stage i).dd,map_zero]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,zero_add]

theorem sumD_push (n : ℤ) (x : T.DS n) :
    T.sumD n (T.push n x) = T.push (n+1) (T.sumD n x) := by
  refine T.ds_induction (fun x => T.sumD n (T.push n x) = T.push (n+1) (T.sumD n x)) x ?_ ?_ ?_
  · dsimp only; simp only [map_zero]
  · intro i y
    rw [push_ins,sumD_ins,sumD_ins,push_ins,(T.move i (i+1) (Nat.le_succ _)).comm]
  · intro x y hx hy
    rw [map_add,map_add,map_add,map_add,hx,hy]

theorem sumD_diff (n : ℤ) (x : T.DS n) :
    T.sumD n (T.diff n x) = T.diff (n+1) (T.sumD n x) := by
  simp only [diff,LinearMap.sub_apply,LinearMap.id_apply,map_sub,sumD_push]

theorem send_d (n : ℤ) (x : T.DS n) :
    T.colD n (T.send n x) = T.send (n+1) (T.sumD n x) := by
  refine T.ds_induction (fun x => T.colD n (T.send n x) = T.send (n+1) (T.sumD n x)) x ?_ ?_ ?_
  · dsimp only; simp only [map_zero]
  · intro i y
    rw [send_ins,colD_put,sumD_ins,send_ins]
  · intro x y hx hy
    rw [map_add,map_add,map_add,map_add,hx,hy]

def hocolim : Cochain.{u,v} Λ where
  X n := T.DS n × T.DS (n+1)
  d n := ((T.sumD n).comp (LinearMap.fst _ _ _) +
    (T.diff (n+1)).comp (LinearMap.snd _ _ _)).prod
    (-(T.sumD (n+1)).comp (LinearMap.snd _ _ _))
  dd n x := by
    apply Prod.ext
    · change T.sumD (n+1) (T.sumD n x.1 + T.diff (n+1) x.2) +
        T.diff (n+1+1) (-T.sumD (n+1) x.2) = 0
      rw [map_add,sumD_sq,sumD_diff,map_neg,zero_add,add_neg_cancel]
    · change -T.sumD (n+1+1) (-T.sumD (n+1) x.2) = 0
      rw [map_neg,sumD_sq,neg_zero,neg_zero]

def telescopeProjection : Chain T.hocolim T.colim where
  app n := (T.send n).comp (LinearMap.fst _ _ _)
  comm n x := by
    change T.colD n (T.send n x.1) = T.send (n+1) (T.sumD n x.1 + T.diff (n+1) x.2)
    rw [send_d,map_add,send_diff,add_zero]

theorem telescope_cover : Cover T.telescopeProjection := by
  constructor
  · intro n y
    obtain ⟨x,hx⟩ := T.send_surj n y
    exact ⟨(x,0),hx⟩
  · intro n z hz hp
    have h : T.sumD (n+1) z.1 + T.diff (n+1+1) z.2 = 0 := congrArg Prod.fst hz
    obtain ⟨a,ha⟩ := T.send_kernel (n+1) z.1 hp
    rw [← ha,sumD_diff,← map_add] at h
    have he := T.diff_zero _ _ h
    refine ⟨(0,a), Prod.ext ?_ ?_, map_zero (T.send n)⟩
    · change T.sumD n 0 + T.diff (n+1) a = z.1
      rw [map_zero,zero_add,ha]
    · change -T.sumD (n+1) a = z.2
      exact (eq_neg_of_add_eq_zero_right he).symm

def intoTelescope (i : ℕ) : Chain (T.stage i) T.hocolim where
  app n := (T.ins n i).prod 0
  comm n x := by
    apply Prod.ext
    · change T.sumD n (T.ins n i x) + T.diff (n+1) 0 = _
      rw [map_zero,add_zero,sumD_ins]
      rfl
    · change -T.sumD (n+1) 0 = 0
      rw [map_zero,neg_zero]

end Seq

namespace Projection
variable {T : Seq.{u,v} Λ} (p : Projection T E)

def fromHocolim : Chain T.hocolim E := p.toBase.comp T.telescopeProjection

theorem fromHocolim_stage (i : ℕ) (n : ℤ) (x : T.part n i) :
    p.fromHocolim.app n ((T.intoTelescope i).app n x) = (p.leg i).app n x := by
  change p.descend n (T.send n (T.ins n i x)) = _
  rw [Seq.send_ins,descend_put]

theorem hocolim_quasi (onto : ∀ n, Function.Surjective ((p.leg 0).app n))
    (exactAt : p.EventuallyExact) : Quasi p.fromHocolim :=
  (p.cover onto exactAt).quasi.comp T.telescope_cover.quasi

end Projection

#print axioms Seq.telescope_cover
#print axioms Projection.fromHocolim_stage
#print axioms Projection.hocolim_quasi
end
end HigherReconstruction.DiagonalCech

