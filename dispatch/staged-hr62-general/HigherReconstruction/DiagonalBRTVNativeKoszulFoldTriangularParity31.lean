import HigherReconstruction.DiagonalBRTVNativeKoszulFoldTriangularPrimitive31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldParity31

/-! The explicit cone primitive is odd for the actual Fold parity
projectors, including the source-cone shift. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F}
variable (f : A ⟶ B)
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def foldTriangularParity31 (p : ℤ) :
    Module.End (P k I) (foldTriangularCarrier31 (A:=A) (B:=B)) :=
  ((foldParityProject31 B p).comp (LinearMap.fst _ _ _)).prod
    ((foldParityProject31 A (p+1)).comp (LinearMap.snd _ _ _))

theorem foldTriangularPrimitive_odd31
    (uA : Module.End (P k I) (foldTotalCarrier31 A))
    (uB : Module.End (P k I) (foldTotalCarrier31 B))
    (hA : ∀ p q : ℤ, q%2=(p+1)%2 → ∀ x,
      foldParityProject31 A q (uA x) = uA (foldParityProject31 A p x))
    (hB : ∀ p q : ℤ, q%2=(p+1)%2 → ∀ x,
      foldParityProject31 B q (uB x) = uB (foldParityProject31 B p x))
    (p q : ℤ) (hp : q%2=(p+1)%2) (z : foldTriangularCarrier31 (A:=A) (B:=B)) :
    foldTriangularParity31 q (foldTriangularPrimitive31 f uA uB z) =
      foldTriangularPrimitive31 f uA uB (foldTriangularParity31 p z) := by
  let g := foldTotalMap31 f
  have hg (x : foldTotalCarrier31 A) :
      foldParityProject31 B p (g x) = g (foldParityProject31 A p x) :=
    LinearMap.congr_fun (foldParityProject_map31 f p) x
  have hQ : foldParityProject31 B q (uB (g (uA z.2))) =
      uB (g (uA (foldParityProject31 A (p+1) z.2))) := by
    calc
      _ = uB (foldParityProject31 B p (g (uA z.2))) := hB p q hp _
      _ = uB (g (foldParityProject31 A p (uA z.2))) := congrArg uB (hg (uA z.2))
      _ = _ := congrArg (fun x => uB (g x)) (hA (p+1) p (by omega) z.2)
  apply Prod.ext
  · change foldParityProject31 B q (uB z.1 + uB (g (uA z.2))) =
      uB (foldParityProject31 B p z.1) + uB (g (uA (foldParityProject31 A (p+1) z.2)))
    rw [map_add,hB p q hp z.1,hQ]
  · change foldParityProject31 A (q+1) (-(uA z.2)) =
      -(uA (foldParityProject31 A (p+1) z.2))
    rw [map_neg,hA (p+1) (q+1) (by omega) z.2]

#print axioms foldTriangularPrimitive_odd31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
