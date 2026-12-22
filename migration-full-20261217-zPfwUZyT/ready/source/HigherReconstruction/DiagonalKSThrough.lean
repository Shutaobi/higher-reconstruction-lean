import HigherReconstruction.DiagonalKSAdditive
import Mathlib.Data.Fintype.BigOperators
noncomputable section
namespace HigherReconstruction.PointRecovery.KS
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts)
universe u v w z
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 100000

/-- Finite additive closure of all integral shifts, encoded by the
  homogeneous components of the two retraction arrows. -/
structure Through (U V : Probe A p) (B : Type w) [Fintype B] where
  i : B → ℤ
  j : B → ℤ
  e : ∀ b, j b + i b = 0
  f : ∀ b, Hom U V (i b)
  g : ∀ b, Hom V U (j b)
  back : (∑ b, comp (e b) (g b) (f b)) = ident U

theorem middle (d : j+i=0) (a : q+n=0) (e : (j+q)+(n+i)=0)
    (g : Hom V U j) (x : Hom W V q) (y : Hom V W n) (f : Hom U V i) :
    comp e (comp rfl g x) (comp rfl y f) =
      comp d g (comp (zero_add i) (comp a x y) f) := by
  rw [reassoc rfl e (show q+(n+i)=i by omega) d g x _,
    ← reassoc a (zero_add i) rfl (show q+(n+i)=i by omega)]

def Through.trans {B C : Type*} [Fintype B] [Fintype C] (a : Through U V B) (b : Through V W C) :
    Through U W (B × C) where
  i v := b.i v.2 + a.i v.1
  j v := a.j v.1 + b.j v.2
  e v := by have := b.e v.2; have := a.e v.1; omega
  f v := comp rfl (b.f v.2) (a.f v.1)
  g v := comp rfl (a.g v.1) (b.g v.2)
  back := by
    rw [Fintype.sum_prod_type,← a.back]
    apply Finset.sum_congr rfl
    intro i _
    have eq := comp_sum (a.e i) (a.g i)
      (fun j => comp (zero_add _) (comp (b.e j) (b.g j) (b.f j)) (a.f i))
    rw [← sum_comp,b.back,(units _).1] at eq
    refine Eq.trans ?_ eq.symm
    apply Finset.sum_congr rfl
    intro j _
    exact middle (a.e i) (b.e j) _ _ _ _ _

def Through.single (x : Hom U V 0) (y : Hom V U 0) (h : comp (zero_add _) y x = ident U) :
    Through U V Unit where
  i _ := 0
  j _ := 0
  e _ := rfl
  f _ := x
  g _ := y
  back := by simpa using h

#print axioms Through.trans
#print axioms Through.single
end HigherReconstruction.PointRecovery.KS
end
