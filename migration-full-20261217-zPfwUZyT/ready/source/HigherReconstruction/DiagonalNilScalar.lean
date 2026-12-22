import HigherReconstruction.DiagonalNilCenter
import HigherReconstruction.DiagonalEnhancementScalar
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
    (P : Probe A p → Prop) (r : A) (x : Subtype P)

theorem scalar_power (n : ℕ) :
    (scalar φ P r).power n = scalar φ P (r^n) := by
  induction n with
  | zero =>
    apply Table.Center.ext
    intro y
    rw [pow_zero]
    apply congrArg (cls ((framed φ P).dg.hom y y) 0)
    exact Subtype.ext (one_smul A (idP y.val)).symm
  | succ n ih =>
    rw [Table.Center.power,ih,pow_succ]
    apply Table.Center.ext
    intro y
    change (framed φ P).dg.comp (zero_add 0) (cls ((framed φ P).dg.hom y y) 0
      (scalarCycle φ P (r^n) y)) (cls ((framed φ P).dg.hom y y) 0 (scalarCycle φ P r y)) = _
    rw [Table.comp_cls]
    apply congrArg (cls ((framed φ P).dg.hom y y) 0)
    apply Subtype.ext
    change op (zero_add 0) (r^n • idP y.val) (r • idP y.val) = (r^n*r) • idP y.val
    apply Subtype.ext
    apply LinearMap.ext
    intro t
    exact (mul_smul (r^n) r t).symm

theorem kills_iff : (scalar φ P r).val x = 0 ↔ Nonempty (Kills x.val.obj r) := by
  let C := (framed φ P).dg.hom x x
  constructor
  · intro h
    obtain ⟨u,hu⟩ := class_at_zero (D:=C) (scalarCycle φ P r x) h
    refine ⟨⟨u.val,fun n t e => ?_,fun t => ?_⟩⟩
    · rw [sub_eq_add_neg]
      exact u.property n t e
    · have e := hom_apply x.val.obj x.val.obj (-1) u t
      rw [twist,if_neg (by decide),sub_neg_eq_add] at e
      exact e.symm.trans (congrArg (fun z : C.X 0 => z.val t) hu)
  · rintro ⟨h⟩
    let u : C.X (-1) := ⟨h.H,fun n t e => by rw [← sub_eq_add_neg]; exact h.degree n t e⟩
    have hu : C.d (-1) u = (scalarCycle φ P r x).val := by
      apply Subtype.ext
      apply LinearMap.ext
      intro t
      have e := hom_apply x.val.obj x.val.obj (-1) u t
      rw [twist,if_neg (by decide),sub_neg_eq_add] at e
      exact e.trans (h.eqn t)
    change cls C 0 (scalarCycle φ P r x) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact (boundary_at (D:=C) (n:=-1) _).mpr ⟨u,hu⟩

#print axioms scalar_power
#print axioms kills_iff
end HigherReconstruction.PointRecovery.Morita
end
