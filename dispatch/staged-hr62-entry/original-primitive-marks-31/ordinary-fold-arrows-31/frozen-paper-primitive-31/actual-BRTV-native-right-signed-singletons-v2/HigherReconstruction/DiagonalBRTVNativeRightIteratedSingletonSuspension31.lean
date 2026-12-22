import HigherReconstruction.DiagonalBRTVNativeSizedRightSuspendMatch31
import HigherReconstruction.DiagonalBRTVNativeSingletonRightSuspensionMatch31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Every actual nonnegative iterated literal suspension of an original
representable is represented by another actual label, using only the
given native shifts and their same-arrow signed comparisons. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory DiagonalRight NativeSizedDGRight31
open DiagonalClasses (pick cls_pick)
universe u
variable {k : Type u} [Field k] {S : Type (u+1)} {L : Table.{u,u+1,u+1} k S}

private def originalClosedMatch_of_iso31 {U : Type (u+2)} (T : Table.{u,u+1,u+2} k U)
    {A B : U} (e : (⟨A⟩ : OriginalHZeroObj31 T) ≅ ⟨B⟩) : T.Match A B := by
  let f : T.ZMap A B 0 := pick (T.hom A B) 0 e.hom
  let g : T.ZMap B A 0 := pick (T.hom B A) 0 e.inv
  have hf : degreeZero f = e.hom := cls_pick e.hom
  have hg : degreeZero g = e.inv := cls_pick e.inv
  refine ⟨f,g,?_,?_⟩
  · exact (congrArg₂ (T.comp (zero_add (0:ℤ))) hg hf).trans e.hom_inv_id
  · exact (congrArg₂ (T.comp (zero_add (0:ℤ))) hf hg).trans e.inv_hom_id

def nativeRightIteratedSuspend31 {Q : Source.{u,u+1,u+1} k} (M : ModuleR Q) : ℕ → ModuleR Q
  | 0 => M
  | n+1 => suspend (nativeRightIteratedSuspend31 M n)

theorem nativeRightIteratedSingletonSuspension_covered31 (h : L.Shifts) (Y : S) (n : ℕ) :
    ∃ X : S, Nonempty ((sizedRightAllTable31 (singletonRightSource31 L)).Match
      (singletonRightRep31 L X) (nativeRightIteratedSuspend31 (singletonRightRep31 L Y) n)) := by
  let T := sizedRightAllTable31 (singletonRightSource31 L)
  induction n with
  | zero => exact ⟨Y,⟨Match.refl T (singletonRightRep31 L Y)⟩⟩
  | succ n ih =>
    obtain ⟨X,⟨a⟩⟩ := ih
    obtain ⟨Z,hZ⟩ := h X 1
    obtain ⟨m⟩ := singletonRightSuspensionMatch_of_shift31 hZ
    obtain ⟨b⟩ := sizedRightSuspend_preservesMatch31 a
    let c := (originalHZeroMatchIso31 T m).trans (originalHZeroMatchIso31 T b)
    exact ⟨Z,⟨originalClosedMatch_of_iso31 T c⟩⟩

#print axioms nativeRightIteratedSingletonSuspension_covered31
end HigherReconstruction.PointRecovery.Morita.Table
end
