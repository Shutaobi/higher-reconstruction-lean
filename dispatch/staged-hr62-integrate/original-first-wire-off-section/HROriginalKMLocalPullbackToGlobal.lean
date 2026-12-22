import HROriginalKMPullbackTransportInv
import HROriginalKMOffRestrictedCoverSnd

/-! Cartesian charts of a genuine global base change, derived
directly from its two universal properties. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMLocalPullbackToGlobal
universe u
variable {L Z C X Y B : Scheme.{u}}
variable {r : Z ⟶ X} {s : Z ⟶ Y} {p : X ⟶ B} {q : Y ⟶ B}
variable (h : IsPullback r s p q)
variable {l : L ⟶ C} {t : L ⟶ Y} {j : C ⟶ X}
variable (k : IsPullback l t (j ≫ p) q)

def chartToGlobalBaseChange : L ⟶ Z :=
  h.lift (l ≫ j) t (by simpa only [Category.assoc] using k.w)

theorem chartToGlobalBaseChange_reads_old :
    chartToGlobalBaseChange h k ≫ r = l ≫ j := h.lift_fst _ _ _

theorem chartToGlobalBaseChange_reads_target :
    chartToGlobalBaseChange h k ≫ s = t := h.lift_snd _ _ _

theorem chartToGlobalBaseChange_isPullback : IsPullback (chartToGlobalBaseChange h k) l r j := by
  refine ⟨⟨chartToGlobalBaseChange_reads_old h k⟩, ⟨?_⟩⟩
  let test (D : PullbackCone r j) : D.snd ≫ (j ≫ p) = (D.fst ≫ s) ≫ q := by
    calc
      _ = (D.snd ≫ j) ≫ p := (Category.assoc _ _ _).symm
      _ = (D.fst ≫ r) ≫ p := congrArg (fun a => a ≫ p) D.condition.symm
      _ = D.fst ≫ (r ≫ p) := Category.assoc _ _ _
      _ = D.fst ≫ (s ≫ q) := congrArg (fun a => D.fst ≫ a) h.w
      _ = _ := (Category.assoc _ _ _).symm
  let m (D : PullbackCone r j) := k.lift D.snd (D.fst ≫ s) (test D)
  have ml (D : PullbackCone r j) : m D ≫ l = D.snd := k.lift_fst _ _ _
  have mt (D : PullbackCone r j) : m D ≫ t = D.fst ≫ s := k.lift_snd _ _ _
  refine PullbackCone.IsLimit.mk _ m ?_ ml ?_
  · intro D
    apply h.hom_ext
    · rw [Category.assoc, chartToGlobalBaseChange_reads_old, ← Category.assoc, ml]
      exact D.condition.symm
    · rw [Category.assoc, chartToGlobalBaseChange_reads_target, mt]
  · intro D v hv hv'
    apply k.hom_ext
    · rw [hv', ml]
    · rw [mt, ← hv, Category.assoc, chartToGlobalBaseChange_reads_target]

#print axioms chartToGlobalBaseChange_reads_old
#print axioms chartToGlobalBaseChange_reads_target
#print axioms chartToGlobalBaseChange_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMLocalPullbackToGlobal
