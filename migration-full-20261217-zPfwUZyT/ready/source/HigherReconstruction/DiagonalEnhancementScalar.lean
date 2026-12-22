import HigherReconstruction.DiagonalEnhancementFramed
import HigherReconstruction.DiagonalEnhancementCenter
import HigherReconstruction.DiagonalTargetScalar
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


variable {A : Type v} [CommRing A] {p : Periodic A} (φ : k →+* A)
    (P : Probe A p → Prop)

def scalarCycle (r : A) (x : Subtype P) : (framed φ P).dg.ZMap x x 0 :=
  ⟨r • idP x.val,show (H x.val x.val).d 0 (r • idP x.val)=0 by
    rw [map_smul,idP_closed,smul_zero]⟩

def scalar (r : A) : (framed φ P).dg.Center where
  val x := cls ((framed φ P).dg.hom x x) 0 (scalarCycle φ P r x)
  natural {x y} f := by
    obtain ⟨f,rfl⟩ := (exacts _ _).mkQ_surjective f
    rw [Table.comp_cls,Table.comp_cls]
    apply congrArg (cls ((framed φ P).dg.hom x y) 0)
    apply Subtype.ext
    let t : Ar x.val y.val 0 := f.val
    change op (zero_add 0) (r • idP y.val) t = op (zero_add 0) t (r • idP x.val)
    rw [map_smul,LinearMap.smul_apply,map_smul]
    rfl

open MvPowerSeries DiagonalPowerBoxes
variable {I : Type v} {p' : Periodic (R k I)}
theorem nulls (Q : Probe (R k I) p' → Prop) (y : Subtype Q)
    (h : ∀ i : I, (scalar (algebraMap k (R k I)) Q (X i)).val y = 0) : NullAt y.val := by
  intro i
  obtain ⟨u,hu⟩ := class_at_zero (D:=(framed (algebraMap k (R k I)) Q).dg.hom y y)
    (scalarCycle (algebraMap k (R k I)) Q (X i) y) (h i)
  refine ⟨⟨u.val,fun n t e => ?_,kills_apply (V:=y.val) (i:=i) u hu⟩⟩
  rw [sub_eq_add_neg]
  exact u.property n t e

#print axioms scalar
#print axioms nulls
end HigherReconstruction.PointRecovery.Morita
end
