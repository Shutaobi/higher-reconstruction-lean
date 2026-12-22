import HigherReconstruction.HRMarkedWalkCupLeibniz
import HigherReconstruction.HRMarkedNativeCupCohomology
import HigherReconstruction.DiagonalSignedExact

/-!
# The actual one-object Walk product respects the actual boundary relation

The closed multilinear Walk cup and the existing raw tensor product
have the same complete Taylor symbol, not just their arity zero
parts. Their cycles themselves are equal under the original Frame.
The native quotient theorem therefore proves descent for the original
Signed.Rel in every degree. No global graph comparison is used.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension
open PointRecovery.Morita PointRecovery.Morita.Table Table.Walk
open NativeCup
universe u v
variable {k : Type u} [Field k] {A : Type v} {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
  {p q : ℤ}
local notation "B" => (Table.single U)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

theorem audit_walk_cup_bar_cycle (c : Walk.Cycle B (p+1)) (d : Walk.Cycle B (q+1)) :
    toBar N (p:=p+q+1) (auditWalkCupCycle N (p:=p) (q:=q) c d) =
      auditNativeCupCycle D (p:=p) (q:=q) (toBar N (p:=p) c) (toBar N (p:=q) d) := by
  apply Splice.symbol_inj
  rw [audit_native_cup_cycle_symbol D]
  have R : Reads (p:=p+q+1) N (auditWalkCupCycle N (p:=p) (q:=q) c d).terms
      (auditTensorCup D (q+1) (symbol (toBar N (p:=p) c)) (symbol (toBar N (p:=q) d))) := by
    intro x y n w e
    exact (Reads.audit_walk_cup (k:=k) (p:=p) (q:=q)
      (toBar_reads N (p:=p) c) (toBar_reads N (p:=q) d)) w e
  exact Reads.tensor_unique (toBar_reads N (p:=p+q+1) (auditWalkCupCycle N (p:=p) (q:=q) c d)) (@R)

theorem audit_walk_cup_hh_class (c : Walk.Cycle B (p+1)) (d : Walk.Cycle B (q+1)) :
    D.bar.cls (p+q+1) (toBar N (p:=p+q+1) (auditWalkCupCycle N (p:=p) (q:=q) c d)) =
      auditNativeHHCup D p q (D.bar.cls p (toBar N (p:=p) c)) (D.bar.cls q (toBar N (p:=q) d)) := by
  rw [audit_walk_cup_bar_cycle N,audit_native_hh_cup_mk D]

theorem audit_walk_cup_signed_rel {c c' : Walk.Cycle B (p+1)} {d d' : Walk.Cycle B (q+1)}
    (hc : Rel (p:=p) c c') (hd : Rel (p:=q) d d') :
    Rel (p:=p+q+1) (auditWalkCupCycle N (p:=p) (q:=q) c d)
      (auditWalkCupCycle N (p:=p) (q:=q) c' d') := by
  apply (quotient_iff N (p:=p+q+1) _ _).mp
  rw [audit_walk_cup_hh_class N c d,audit_walk_cup_hh_class N c' d',
    (quotient_iff N (p:=p) c c').mpr hc,(quotient_iff N (p:=q) d d').mpr hd]

#print axioms audit_walk_cup_bar_cycle
#print axioms audit_walk_cup_hh_class
#print axioms audit_walk_cup_signed_rel
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
