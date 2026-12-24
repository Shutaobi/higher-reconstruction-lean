import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneCompleteCurvatureIffOldRows
import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneFacesSameOmegaZero
import HigherReconstruction.HRFormsMCModel

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.CompletedInterval
open DR.Simplicial
variable {k : Type} [Field k] [CharZero k]

/-- Old polynomial interval law with both specified vertices, on the identical
actual window towers of the HRForms operation when read by the verified
degree pair (the old field coefficient includes the minus sign). -/
def NativeOldIntervalRows31 (A : Ops k) (u v : A.Zero 0) :=
  {q : IntervalPair31 A // ∀ m : ℕ,
    Equations (A.δ (-1) m) (A.δ 0 m) (A.B 0 (-1) m) (A.B 0 0 m)
      (A.nativePointWindow31 u m) (A.nativePointWindow31 v m)
      (q.1.val m) (q.2.val m)}

theorem nativeActualLineLaws31 (A : Ops k) (flip : A.IntervalMixedFlip31)
    (u v : A.Zero 0) (z : A.Zero 1) :
    (A.MC z ∧ A.restrict (fun _ : Fin 1 => (1:Fin 2)) z = u ∧
      A.restrict (fun _ : Fin 1 => (0:Fin 2)) z = v) ↔
      ∀ m : ℕ, Equations (A.δ (-1) m) (A.δ 0 m) (A.B 0 (-1) m) (A.B 0 0 m)
        (A.nativePointWindow31 u m) (A.nativePointWindow31 v m)
        ((intervalPairRead31 A z).1.val m) ((intervalPairRead31 A z).2.val m) := by
  constructor
  · rintro ⟨mc,hu,hv⟩ m
    obtain ⟨hc,he⟩ := (A.intervalCompleteMCOldRows31 z flip).mp mc m
    have h0 := (A.nativeIntervalFacePointIff31 (1:Fin 2) z u).mp hu m
    have h1 := (A.nativeIntervalFacePointIff31 (0:Fin 2) z v).mp hv m
    exact ⟨by simpa using h0,by simpa using h1,hc,he⟩
  · intro h
    refine ⟨(A.intervalCompleteMCOldRows31 z flip).mpr (fun m =>
      ⟨(h m).curvature,(h m).evolution⟩),?_,?_⟩
    · apply (A.nativeIntervalFacePointIff31 (1:Fin 2) z u).mpr
      intro m
      simpa using (h m).start
    · apply (A.nativeIntervalFacePointIff31 (0:Fin 2) z v).mpr
      intro m
      simpa using (h m).finish

/-- The old polynomial lines and genuine HRForms arcs with these two
specified zero-simplices are equivalent on the SAME unmarked coefficient
pair, with the explicit negative mixed coordinate. -/
def nativeActualArcOldLineEquiv31 (A : Ops k) (flip : A.IntervalMixedFlip31)
    (u v : (locus A).obj 0) :
    NativeOldIntervalRows31 A u.val v.val ≃ (locus A).Arc u v := by
  let E : {z : A.Zero 1 // A.MC z ∧
      A.restrict (fun _ : Fin 1 => (1:Fin 2)) z = u.val ∧
      A.restrict (fun _ : Fin 1 => (0:Fin 2)) z = v.val} ≃
      NativeOldIntervalRows31 A u.val v.val :=
    (intervalPairEquiv31 A).subtypeEquiv (nativeActualLineLaws31 A flip u.val v.val)
  refine E.symm.trans ?_
  exact
    { toFun := fun z => ⟨⟨z.val,z.property.1⟩,
        Subtype.ext z.property.2.1,Subtype.ext z.property.2.2⟩
      invFun := fun a => ⟨a.val.val,a.val.property,
        congrArg Subtype.val a.property.1,congrArg Subtype.val a.property.2⟩
      left_inv := fun z => Subtype.ext rfl
      right_inv := fun a => Subtype.ext rfl }

#print axioms nativeActualLineLaws31
#print axioms nativeActualArcOldLineEquiv31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
