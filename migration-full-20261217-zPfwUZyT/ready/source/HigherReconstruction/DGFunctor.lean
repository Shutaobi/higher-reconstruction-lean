import HigherReconstruction.DGTotal
import HigherReconstruction.DGUnit

/-!
# Coefficient, h and unit compatibility of the actual §6.2 map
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

namespace Pointed
variable (D : Pointed A) (E : Pointed B) (F : Arrow A B) (h : D.Hom E F)
open Pieces.Products

theorem map_base (x : Dual k W) :
    (D.barMap E F h).f (E.base.f x) = D.base.f (F.pc.f x) := by
  funext q
  change (D.barMap E F h).f (put 0 x) q = put 0 (F.pc.f x) q
  cases q with
  | zero => rw [D.barMap_zero,put_apply,put_apply]
  | succ q => rw [D.barMap_word,put_other 0 (q+1) (by omega),map_zero,put_other 0 (q+1) (by omega)]

include h in
theorem map_left_e : (D.l.restrict F E.l).pc.f E.eL.e = D.eL.e := by
  apply D.l.lift_inj
  rw [D.l.lift_natural F E.l (D.comm_l E F h),E.lifted_eL,D.lifted_eL,h.vertex]

include h in
theorem map_right_e : (D.r.restrict F E.r).pc.f E.eR.e = D.eR.e := by
  apply D.r.lift_inj
  rw [D.r.lift_natural F E.r (D.comm_r E F h),E.lifted_eR,D.lifted_eR,h.vertex]

include h in
theorem map_hWord : ((D.corners.map E.corners F).word 1).pc.f E.hWord = D.hWord := by
  apply LinearMap.ext;intro z
  change pairing E.eL.e E.eR.e
    (TensorProduct.map (D.l.restrict F E.l).f (D.r.restrict F E.r).f z) =
    pairing D.eL.e D.eR.e z
  rw [pair_map]
  change pairing ((D.l.restrict F E.l).pc.f E.eL.e) ((D.r.restrict F E.r).pc.f E.eR.e) z = _
  rw [D.map_left_e E F h,D.map_right_e E F h]

theorem map_h : (D.barMap E F h).f E.h = D.h := by
  funext q
  rw [D.barMap_word,Pointed.h,Pointed.h]
  by_cases hq : 1=q
  · subst q; rw [put_apply,put_apply,D.map_hWord E F h]
  · rw [put_other 1 q hq,map_zero,put_other 1 q hq]

#print axioms map_h
#print axioms map_base
end Pointed

namespace AlgebraData.Hom
variable {D : AlgebraData A} {E : AlgebraData B} (t : D.Hom E)

theorem base_compat (x : Dual k W) :
    t.induced.f (E.pointed.base.f x) = D.pointed.base.f (t.f.f x) := by
  have h := D.pointed.map_base E.pointed t.arrow t.multiplicative x
  rw [t.arrow_pc] at h
  exact h

theorem h_compat : t.induced.f E.pointed.h = D.pointed.h :=
  D.pointed.map_h E.pointed t.arrow t.multiplicative

theorem unit_compat (r : E.pointed.UnitAt) (s : D.pointed.UnitAt) (hu : t.f.f r.one = s.one) :
    t.induced.f r.lift = s.lift := (t.base_compat _).trans (congrArg D.pointed.base.f hu)

#print axioms unit_compat
#print axioms h_compat
end AlgebraData.Hom
end HigherReconstruction.PCDual
