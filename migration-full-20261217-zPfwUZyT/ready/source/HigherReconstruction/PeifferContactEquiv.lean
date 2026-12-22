import HigherReconstruction.PeifferContactPotential

/-! # At equal pair count the split epimorphism is an automorphism of disks -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries Axis.Residual Axis.Residual.Small
open scoped Classical
namespace Split
universe u
variable {k I J U V : Type u} [Field k] [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype U] [DecidableEq U] [Fintype V]
  (A : Split k I J) (B : Split k U V)
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200

variable (f : V ↪ J)
  (e : MvPowerSeries A.residual k ≃ₐ[k] MvPowerSeries B.residual k)
  (r : (MvPowerSeries B.residual k)ˣ)

theorem undo_back {x : MvPowerSeries I k} {y : MvPowerSeries U k}
    (h : A.restore B f e r y = A.inc (e.symm ↑(r⁻¹)) * x) :
    A.restore B f e r (B.inc r * y) = x := by
  rw [map_mul,h,restore,motion_base,← mul_assoc,←map_mul,←map_mul,
    Units.mul_inv,map_one,map_one,one_mul]

theorem retract_map (o : A.o.isSome = B.o.isSome) (s : Function.Surjective f) :
    (A.restore B f e r).comp (A.project B f e r) = AlgHom.id k (MvPowerSeries I k) := by
  apply disk_ext
  refine A.cases_axis _ ?_ ?_ ?_ ?_
  · intro j
    obtain ⟨i,rfl⟩ := s j
    rw [AlgHom.comp_apply,project_y]
    exact A.undo_back B f e r (B.motion_y A _ _ _ i)
  · intro j
    obtain ⟨i,rfl⟩ := s j
    rw [AlgHom.comp_apply,project_w]
    exact A.undo_back B f e r (B.motion_w A _ _ _ i)
  · intro i hi
    rw [AlgHom.comp_apply,project,motion_axis _ _ _ _ _ hi]
    have h : axis k A.o = X i := congrArg (axis k) hi.symm
    have w := B.motion_odd A (fun i => some (f i)) e.symm (e.symm ↑(r⁻¹)) o.symm
    rw [h] at w
    exact A.undo_back B f e r w
  · intro i
    rw [AlgHom.comp_apply,←inc_var A i,project_base,restore,motion_base,
      AlgEquiv.symm_apply_apply]
    rfl

theorem disk_bijective (o : A.o.isSome = B.o.isSome) (s : Function.Surjective f) :
    Function.Bijective (A.project B f e r) := by
  have l : Function.LeftInverse (A.restore B f e r) (A.project B f e r) :=
    fun x => DFunLike.congr_fun (A.retract_map B f e r o s) x
  exact ⟨l.injective,A.onto B f e r o⟩

variable [CharZero k]
theorem extend_contact (roots : HHPrimitive.Block.RootCondition k)
    (o : A.o.isSome = B.o.isSome) (h : Contact A.h B.h)
    (count : Fintype.card J = Fintype.card V) :
    Contact A.potential B.potential := by
  obtain ⟨φ,u,hu,m⟩ := h
  obtain ⟨t,ht⟩ := sqrt_unit roots u hu
  obtain ⟨g⟩ := Fintype.card_eq.mp count.symm
  let F := A.project B g.toEmbedding φ t
  have b : Function.Bijective F := A.disk_bijective B g.toEmbedding φ t o g.surjective
  refine ⟨AlgEquiv.ofBijective F b,B.inc u,hu.map B.inc,?_⟩
  rw [←ht] at m ⊢
  exact A.project_potential B g.toEmbedding φ t o m

#print axioms extend_contact
end Split
end HigherReconstruction.Characteristic.K.HExt.Polar

