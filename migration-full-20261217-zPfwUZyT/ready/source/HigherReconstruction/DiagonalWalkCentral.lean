import HigherReconstruction.DiagonalWalkLow
import HigherReconstruction.DiagonalGraphStrict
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


variable (z₀ : L.Strict)

def constant : TermsAt L 0 := fun {x _ n} u h =>
  Walk.rec (motive:=fun y w => w.deg+0=n → (L.hom x y).X n)
    (fun e => (show (0:ℤ)=n from e) ▸ (z₀.z x).val)
    (fun _ _ _ _ => 0) u h

theorem constant_head (x : S) : head (constant z₀) x = (z₀.z x).val := rfl
theorem constant_cons (a : (L.hom y z).X p) (u : Walk L x y)
    (h : (cons a u).deg+0=n) : constant z₀ (cons a u) h = 0 := rfl

theorem constant_slot (v : Walk L y z) (u : Walk L x d)
    (h : v.deg+(p-1+u.deg)+0=n) (a : (L.hom d y).X p) :
    Slot (constant z₀) v u h a = 0 := by cases v <;> rfl

theorem constant_linear : Multilinear (constant z₀) :=
  fun v u h => ⟨0,fun a => constant_slot z₀ v u h a⟩

theorem scan_nonempty (a : (L.hom d z).X p) (v : Walk L y d) (u : Walk L x y)
    (h : (cons a v).deg + u.deg + 0 + 1 = n) :
    scan (constant z₀) (cons a v) u h = 0 := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [scan_cons,inside,constant_slot,twist_zero,neg_zero,zero_add]
    have eq : following (constant z₀) (cons a v) b u (n:=n) h = 0 := by
      cases u with
      | nil =>
        erw [following_nil,finalFace,constant_cons,map_zero,LinearMap.zero_apply,twist_zero,neg_zero]
      | cons c u =>
        rw [following_cons,collapse,constant_slot,twist_zero]
    rw [eq,zero_add]
    exact ih (v.append (cons b (.nil _))) (by
      rw [deg_cons,deg_append,deg_cons,deg_nil]
      rw [deg_cons,deg_cons] at h;omega)

theorem constant_closed : Closed (constant z₀) := by
  intro x y n u h
  subst n
  cases u with
  | nil => exact (z₀.z _).property.trans (rhs_empty _ _).symm
  | cons a u =>
    change (L.hom x y).d _ 0 = _
    rw [map_zero]
    cases u with
    | nil =>
      have s : ∀ {p : ℤ} (a : (L.hom x y).X p) {n} (h : p-1+0+0+1=n),
          rhs (constant z₀) (cons a (.nil x)) h = 0 := by
        intro p a n h
        have e : n=p := by omega
        cases e
        rw [rhs_one (constant z₀) a]
        erw [constant_cons,sub_zero,constant_head,constant_head,z₀.commute,sub_self]
      exact (s a _).symm
    | cons b u =>
      erw [rhs,front_cons,constant_cons,map_zero,twist_zero,scan_cons,inside,constant_slot,
        twist_zero,neg_zero,following_cons,collapse,constant_slot,twist_zero]
      simp only [zero_add]
      exact (scan_nonempty z₀ a (.nil _) (cons b u) _).symm

#print axioms constant_linear
#print axioms constant_closed
end Walk
end Table
end HigherReconstruction.PointRecovery.Morita
end
