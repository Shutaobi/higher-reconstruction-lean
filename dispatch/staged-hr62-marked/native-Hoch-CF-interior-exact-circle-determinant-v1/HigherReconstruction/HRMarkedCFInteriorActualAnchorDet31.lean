import HigherReconstruction.HRMarkedCFInteriorActualAnchorColumns31

/-! Ordered circle factor of the actual original moving angle matrix.
The angular coordinate is first, and its one and the zero top row are
proved on the same chosen edge. This gives the fixed-axis determinant
without adding an orientation sign from a hidden re-enumeration. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r : ℕ} {i j : Vertices r}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000

abbrev CFInteriorUnchosen31 (a : Axes r) := {e : Axes r // e ≠ a}

def cfInteriorActualFixedMatrix31 (E : Edges r) (X : CFInteriorAxisFibre31 K i j)
    (a : Axes r) (v : CFInteriorUnchosen31 a → Vertices r → K × K) :
    Matrix (CFInteriorUnchosen31 a) (CFInteriorUnchosen31 a) K :=
  Matrix.of fun e c =>
    dArg (X.points.val (E.dst e.val) - X.points.val (E.src e.val))
      (v c (E.dst e.val) - v c (E.src e.val))

def cfInteriorActualMovingMatrix31 (E : Edges r) (X : CFInteriorAxisFibre31 K i j)
    (u : CFInteriorCircle31 K) (a : Axes r) (v : CFInteriorUnchosen31 a → Vertices r → K × K) :
    Matrix (Fin 1 ⊕ CFInteriorUnchosen31 a) (Fin 1 ⊕ CFInteriorUnchosen31 a) K :=
  Matrix.of fun e c =>
    let g : Axes r := Sum.elim (fun _ => a) Subtype.val e
    Sum.elim (fun _ => cfInteriorMovingRow31 E X (fun _ => 0) u 1 g)
      (fun l => cfInteriorMovingRow31 E X (v l) u 0 g) c

theorem cfInteriorActualMovingBlock31 (E : Edges r) (X : CFInteriorAxisFibre31 K i j)
    (u : CFInteriorCircle31 K) (a : Axes r) (v : CFInteriorUnchosen31 a → Vertices r → K × K)
    (src : E.src a = i) (dst : E.dst a = j)
    (vi : ∀ l, v l i = 0) (vj : ∀ l, v l j = 0) :
    cfInteriorActualMovingMatrix31 E X u a v =
      Matrix.fromBlocks (Matrix.of (fun _ _ : Fin 1 => (1:K))) 0
        (Matrix.of (fun (_ : CFInteriorUnchosen31 a) (_ : Fin 1) => (1:K)))
        (cfInteriorActualFixedMatrix31 E X a v) := by
  apply Matrix.ext
  intro l m
  cases l with
  | inl l =>
    cases m with
    | inl m => exact cfInteriorPickedAnchorRow31 E X (fun _ => 0) u 1 a src dst rfl rfl
    | inr m => exact cfInteriorPickedAnchorRow31 E X (v m) u 0 a src dst (vi m) (vj m)
  | inr l =>
    cases m with
    | inl m => exact cfInteriorPureCircleColumn31 E X u a l.val src dst
    | inr m => exact cfInteriorFixedAxisColumn31 E X (v m) u a l.val src dst (vi m) (vj m)

theorem cfInteriorActualMovingDet31 (E : Edges r) (X : CFInteriorAxisFibre31 K i j)
    (u : CFInteriorCircle31 K) (a : Axes r) (v : CFInteriorUnchosen31 a → Vertices r → K × K)
    (src : E.src a = i) (dst : E.dst a = j)
    (vi : ∀ l, v l i = 0) (vj : ∀ l, v l j = 0) :
    (cfInteriorActualMovingMatrix31 E X u a v).det = (cfInteriorActualFixedMatrix31 E X a v).det := by
  rw [cfInteriorActualMovingBlock31 E X u a v src dst vi vj,Matrix.det_fromBlocks_zero₁₂]
  simp [Matrix.det_fin_one]

#print axioms cfInteriorActualMovingBlock31
#print axioms cfInteriorActualMovingDet31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
