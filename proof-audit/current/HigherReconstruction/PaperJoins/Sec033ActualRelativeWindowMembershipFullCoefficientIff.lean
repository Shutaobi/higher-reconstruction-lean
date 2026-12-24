import HigherReconstruction.PaperJoins.Sec033ActualNativeRelativeSourceTargetWindows
import HigherReconstruction.PaperJoins.Sec033ActualRelativeSourceTargetCompleteFilteredComplexes

/-! Exact relative completeness in the original coefficient windows.
If each old finite cut admits a relative representative, those
representatives give a coherent relative Cauchy system and hence the
same original full coefficient is relative. This is needed in the
reverse direction of the old interval comparison, not only to insert
known relative intervals into the new MC locus. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.DiscChart
open scoped Classical
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

omit [Fintype I] in
theorem relativeSourceWindow_all_iff33 {W : ℕ} {p : ℤ} (x : Weight.Pos k I W p) :
    (∀ m,Weight.window k I W p m x∈relativeSourceWindow33 W p m) ↔ Weight.EtaFree33 x.val := by
  constructor
  · intro h
    have e (m : ℕ) := Submodule.mem_map.mp (h m)
    choose u hu he using e
    let v : ℕ→Weight.relativeSourceTail33 (k:=k) (I:=I) W p 1 :=
      fun m=>⟨(u m).val,(u m).property,hu m⟩
    have H (m n : ℕ) (hmn : m≤n) :
        (v n).val-(v m).val∈Weight.relativeSourceTail33 W p ((m:ℤ)+1) := by
      have E : Weight.window k I W p m (u n)=Weight.window k I W p m (u m) := by
        rw [←Weight.drop_window hmn,he n,Weight.drop_window,he m]
      exact ⟨(Weight.window_eq.mp E),(Weight.etaFreeSpace33 (k:=k) (I:=I)).sub_mem (hu n) (hu m)⟩
    obtain ⟨y,hy⟩ := Weight.relativeSource_realize33 v H
    let z : Weight.Pos k I W p := ⟨y.val,y.property.1⟩
    have E (m : ℕ) : Weight.window k I W p m z=Weight.window k I W p m x :=
      ((Weight.window_eq).mpr (hy m).1).trans (he m)
    have eq : z.val=x.val := (Weight.Shell.sep z x).mpr E
    change Weight.EtaFree33 x.val
    rw [←eq]
    exact y.property.2
  · intro hx m
    exact Submodule.mem_map.mpr ⟨x,hx,rfl⟩

variable (P : Palette k I) [CharZero k]

theorem relativeTargetWindow_all_iff33 {j : Side} {M p : ℤ} (x : Pos P j M p) :
    (∀ m,IntervalQuotient.cut P j M p m x∈relativeTargetWindow33 P j M p m) ↔
      PeriodBalanced33 (Characteristic.Unfold.factor j.parity) x.val := by
  constructor
  · intro h
    have e (m : ℕ) := Submodule.mem_map.mp (h m)
    choose u hu he using e
    let v : ℕ → relativeTargetTail33 P j M 1 p :=
      fun m=>⟨(u m).val,(u m).property,hu m⟩
    have H (m n : ℕ) (hmn : m≤n) :
        (v n).val-(v m).val∈relativeTargetTail33 P j M ((m:ℤ)+1) p := by
      have E : IntervalQuotient.cut P j M p m (u n)=IntervalQuotient.cut P j M p m (u m) := by
        change Submodule.factor (layer_mono P (j:=j) (M:=M) (p:=p) hmn)
          (IntervalQuotient.cut P j M p n (u n))=_
        rw [he n,he m]
        rfl
      have E' := (Submodule.Quotient.eq (layer P j M p m)).mp E
      exact ⟨E',(periodBalancedSpace33 (k:=k) (T:=P.S) (Characteristic.Unfold.factor j.parity)).sub_mem (hu n) (hu m)⟩
    obtain ⟨y,hy⟩ := relativeTarget_realize33 P v H
    let z : Pos P j M p := ⟨y.val,y.property.1⟩
    have E (m : ℕ) : IntervalQuotient.cut P j M p m z=IntervalQuotient.cut P j M p m x :=
      ((Submodule.Quotient.eq (layer P j M p m)).mpr (hy m).1).trans (he m)
    have eq : z.val=x.val := (IntervalQuotient.sep z x).mpr E
    rw [←eq]
    exact y.property.2
  · intro hx m
    exact Submodule.mem_map.mpr ⟨x,hx,rfl⟩

#print axioms relativeSourceWindow_all_iff33
#print axioms relativeTargetWindow_all_iff33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
