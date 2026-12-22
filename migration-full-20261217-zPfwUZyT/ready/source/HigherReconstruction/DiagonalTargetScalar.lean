import HigherReconstruction.DiagonalTargetSplit
import HigherReconstruction.DiagonalCohomology

/-!
# Null homotopies for the actual coordinate action
-/
noncomputable section
namespace HigherReconstruction.PointRecovery
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ}
    {U V L K : Probe (R k I) p}
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 100000
open DiagonalClasses DiagonalEnriched

def scalarH (V : Probe (R k I) p) (i : I) : H (Maps V V) 0 :=
  cls (Maps V V) 0 ((X i : R k I) • (⟨idMap V,closed_id V⟩ : cycles (Maps V V) 0))

theorem class_at_zero {Λ : Type*} [CommRing Λ] {D : Cochain Λ}
    (z : cycles D 0) (h : cls D 0 z = 0) :
    ∃ H : D.X (-1), D.d (-1) H = z.val := by
  have hx : z ∈ exacts D 0 := (Submodule.Quotient.mk_eq_zero _).mp h
  have ht := boundary_at (D:=D) (n:=-1)
  norm_num at ht
  exact (ht _).mp hx

theorem kills_apply {i : I} (u : (Maps V V).X (-1))
    (hu : (Maps V V).d (-1) u = (X i : R k I) • idMap V) (x : V.space) :
    V.obj.D (u.val x) + u.val (V.obj.D x) = (X i : R k I) • x := by
  have h := hom_apply V.obj V.obj (-1) u x
  rw [twist,if_neg (by decide),sub_neg_eq_add] at h
  exact h.symm.trans (congrArg (fun z : (Maps V V).X 0 => z.val x) hu)

theorem nullAt_of_class (h : ∀ i, scalarH V i = 0) : NullAt V := by
  intro i
  let z := (X i : R k I) • (⟨idMap V,closed_id V⟩ : cycles (Maps V V) 0)
  obtain ⟨u,hu⟩ := class_at_zero z (h i)
  refine ⟨⟨u.val,fun n x hx => ?_,kills_apply u hu⟩⟩
  rw [sub_eq_add_neg]
  exact u.property n x hx

#print axioms class_at_zero
#print axioms kills_apply
#print axioms nullAt_of_class
end HigherReconstruction.PointRecovery
end
