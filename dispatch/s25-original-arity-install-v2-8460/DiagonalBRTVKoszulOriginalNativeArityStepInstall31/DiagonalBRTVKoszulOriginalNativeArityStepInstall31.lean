import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeVacuumCorrectionRowsZero31

/-! Install the two actual Koszul contraction rows at one length only,
on the original free-monoid word space and the original native DG side. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice

open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension

open scoped Classical

variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
local notation "Z" => (HExt.model b false)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))

def originalKoszulNativeStepCoord31 (m : Ops k (Sigma (J I)))
    (F : Words k (Sigma (J I)) →ₗ[k] (X).T) (w : List (Sigma (J I))) :
    (Z).c.X (degree g w + 1 + 1) :=
  (show Assemble.Total Z from originalPlusTransferDefect31 X g m F (word w)) (degree g w + 1 + 1)

def originalKoszulNativeStepOpsRow31 (A : Retraction b) (m : Ops k (Sigma (J I)))
    (F : Words k (Sigma (J I)) →ₗ[k] (X).T) (w : List (Sigma (J I))) :
    Letters k (Sigma (J I)) :=
  koszulCoordinateLetters31 (degree g w + 1 + 1)
    (A.p (degree g w + 1 + 1) (originalKoszulNativeStepCoord31 (b := b) m F w))

def originalKoszulNativeStepMapRow31 (A : Retraction b) (m : Ops k (Sigma (J I)))
    (F : Words k (Sigma (J I)) →ₗ[k] (X).T) (w : List (Sigma (J I))) : (X).T :=
  Assemble.put Z (degree g w + 1) (-(A.t (degree g w + 1)
    (originalKoszulNativeStepCoord31 (b := b) m F w)))

def originalKoszulNativeInstallOpsAt31 (A : Retraction b) (m : Ops k (Sigma (J I)))
    (F : Words k (Sigma (J I)) →ₗ[k] (X).T) (N : ℕ) : Ops k (Sigma (J I)) :=
  fun w => m w + if w.length = N then originalKoszulNativeStepOpsRow31 A m F w else 0

def originalKoszulNativeInstallMapAt31 (A : Retraction b) (m : Ops k (Sigma (J I)))
    (F : Words k (Sigma (J I)) →ₗ[k] (X).T) (N : ℕ) :
    Words k (Sigma (J I)) →ₗ[k] (X).T :=
  let delta : Words k (Sigma (J I)) →ₗ[k] (X).T :=
    Finsupp.linearCombination k fun i : FreeMonoid (Sigma (J I)) =>
      let w := FreeMonoid.toList i
      if w.length = N then originalKoszulNativeStepMapRow31 A m F w else 0
  F + delta

theorem originalKoszulNativeInstallOpsAt_read31 (A : Retraction b) (m : Ops k (Sigma (J I)))
    (F : Words k (Sigma (J I)) →ₗ[k] (X).T) (N : ℕ) (w : List (Sigma (J I))) :
    originalKoszulNativeInstallOpsAt31 A m F N w =
      m w + if w.length = N then originalKoszulNativeStepOpsRow31 A m F w else 0 := rfl

theorem originalKoszulNativeInstallMapAt_read31 (A : Retraction b) (m : Ops k (Sigma (J I)))
    (F : Words k (Sigma (J I)) →ₗ[k] (X).T) (N : ℕ) (w : List (Sigma (J I))) :
    originalKoszulNativeInstallMapAt31 A m F N (word w) =
      F (word w) + if w.length = N then originalKoszulNativeStepMapRow31 A m F w else 0 := by
  let V : FreeMonoid (Sigma (J I)) → (X).T := fun i =>
    let v := FreeMonoid.toList i
    if v.length = N then originalKoszulNativeStepMapRow31 A m F v else 0
  change F (word w) +
        (Finsupp.linearCombination k V) (Finsupp.single (FreeMonoid.ofList w) (1 : k)) =
      F (word w) + V (FreeMonoid.ofList w)
  exact congrArg (fun z : (X).T => F (word w) + z)
    ((Finsupp.linearCombination_single (v := V) k 1 (FreeMonoid.ofList w)).trans (one_smul _ _))

#print axioms originalKoszulNativeInstallOpsAt_read31
#print axioms originalKoszulNativeInstallMapAt_read31

end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
