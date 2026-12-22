import HigherReconstruction.DiagonalBRTVNativeKoszulFoldMap31

/-! A native folded triangular cone has an explicit odd primitive when
both original folded endpoints have primitives. The off-diagonal entry
is h_B f h_A. This is the cone closure needed beyond acyclic-only Fold. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F}
variable (f : A ⟶ B)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev foldTriangularCarrier31 := foldTotalCarrier31 B × foldTotalCarrier31 A

def foldTriangularD31 : Module.End (P k I) (foldTriangularCarrier31 (A:=A) (B:=B)) :=
  ((foldTotalCurved31 B).comp (LinearMap.fst _ _ _) +
    (foldTotalMap31 f).comp (LinearMap.snd _ _ _)).prod
    ((-(foldTotalCurved31 A)).comp (LinearMap.snd _ _ _))

def foldTriangularPrimitive31
    (uA : Module.End (P k I) (foldTotalCarrier31 A))
    (uB : Module.End (P k I) (foldTotalCarrier31 B)) :
    Module.End (P k I) (foldTriangularCarrier31 (A:=A) (B:=B)) :=
  (uB.comp (LinearMap.fst _ _ _) +
    uB.comp ((foldTotalMap31 f).comp (uA.comp (LinearMap.snd _ _ _)))).prod
    ((-uA).comp (LinearMap.snd _ _ _))

theorem foldTriangularPrimitive_eq31
    (uA : Module.End (P k I) (foldTotalCarrier31 A))
    (uB : Module.End (P k I) (foldTotalCarrier31 B))
    (hA : ∀ x, foldTotalCurved31 A (uA x) + uA (foldTotalCurved31 A x) = x)
    (hB : ∀ x, foldTotalCurved31 B (uB x) + uB (foldTotalCurved31 B x) = x)
    (z : foldTriangularCarrier31 (A:=A) (B:=B)) :
    foldTriangularD31 f (foldTriangularPrimitive31 f uA uB z) +
      foldTriangularPrimitive31 f uA uB (foldTriangularD31 f z) = z := by
  let DA := foldTotalCurved31 A
  let DB := foldTotalCurved31 B
  let g := foldTotalMap31 f
  have hg (x : foldTotalCarrier31 A) : DB (g x) = g (DA x) :=
    (LinearMap.congr_fun (foldTotalMap_curved31 f) x).symm
  have hQ (x : foldTotalCarrier31 A) :
      DB (uB (g (uA x))) - uB (g (uA (DA x))) = g (uA x) - uB (g x) := by
    have hi : DB (uB (g (uA x))) = g (uA x) - uB (DB (g (uA x))) :=
      eq_sub_of_add_eq (hB (g (uA x)))
    calc
      _ = (g (uA x) - uB (DB (g (uA x)))) - uB (g (uA (DA x))) :=
        congrArg (fun t => t - uB (g (uA (DA x)))) hi
      _ = g (uA x) - (uB (g (DA (uA x))) + uB (g (uA (DA x)))) := by rw [hg]; abel
      _ = _ := by rw [← map_add uB,← map_add g,hA x]
  apply Prod.ext
  · change DB (uB z.1 + uB (g (uA z.2))) + g (-(uA z.2)) +
      (uB (DB z.1+g z.2) + uB (g (uA (-(DA z.2))))) = z.1
    rw [map_add DB,map_neg g,map_add uB,map_neg uA,map_neg g,map_neg uB]
    calc
      _ = (DB (uB z.1) + uB (DB z.1)) +
        ((DB (uB (g (uA z.2))) - uB (g (uA (DA z.2)))) - (g (uA z.2)-uB (g z.2))) := by abel
      _ = _ := by rw [hB z.1,hQ z.2,sub_self,add_zero]
  · change -(DA (-(uA z.2))) + -(uA (-(DA z.2))) = z.2
    rw [map_neg DA,map_neg uA,neg_neg,neg_neg]
    exact hA z.2

#print axioms foldTriangularPrimitive_eq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
