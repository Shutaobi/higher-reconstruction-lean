import HigherReconstruction.HRMarkedCFActualArcOrderedValueSwap31
import HigherReconstruction.HRMarkedCFActualArcLiveHeadSwap31

/-! One true adjacent-edge transposition negates the fixed-colour
coefficient of the same parent tau. The unmatched case is zero and
the matched case uses the actual stock, crossing and target signs. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison PolyComparison.Flow Grid.CFSource
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {b m : ℕ}
set_option maxHeartbeats 1500000

def cfActualArcFixedColourWeight31 (P : Palette k I) (s : Axis b I → ℕ)
    (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I)
    (l : List (CFActualColouredArc31 b m I)) : Exterior k I :=
  (consume s (cfActualArcSites31 l):k) •
    Weight.χ k (cfActualArcWordExponent31 s d l) • cfActualArcOrderedValue31 P x l

theorem cfActualArcFixedColourWeight_read31 (o : Weight.Labels I) (P : Palette k I)
    {s : Axis b I → ℕ} {d : Vertex b m → ℤ} {x : Inputs (Vertex b m) k I}
    (hs : Small s) (hx : Rated d x) (l : List (Arc b m)) (c : Fin l.length → Option I) :
    finish (Relabel.project o) (cfActualTauArcFixed31 o (total s d) l c (encoded o s x)) =
      cfActualArcFixedColourWeight31 P s d x (cfActualArcColourWord31 l c) :=
  cfActualTauArcFixed_separate31 o P hs hx l c

theorem cfActualArcFixedColourWeight_swap31 (P : Palette k I) (s : Axis b I → ℕ)
    (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I) (hs : Small s)
    (l r : List (CFActualColouredArc31 b m I)) (a f : CFActualColouredArc31 b m I) :
    cfActualArcFixedColourWeight31 P s d x (l++a::f::r) =
      -cfActualArcFixedColourWeight31 P s d x (l++f::a::r) := by
  let E := cfActualArcWordExponent31 s d
  have hc := cfActualArcConsume_swap31 s l r a f
  by_cases h : consume s (cfActualArcSites31 (l++a::f::r))=0
  · simp only [cfActualArcFixedColourWeight31,← hc,h,Nat.cast_zero,zero_smul,neg_zero]
  have hh := cfActualArcWordSwap_live31 s d a f l r hs h
  have hχ : Weight.χ k (E (l++a::f::r)+cfActualArcShared31 a.1 f.1 a.2 f.2) =
      -Weight.χ k (E (l++f::a::r)) := by
    rw [← Weight.sign_step]
    apply Weight.sign_congr
    change (cfActualArcWordExponent31 s d (l++a::f::r)+_)%2 =
      (cfActualArcWordExponent31 s d (l++f::a::r)+1)%2
    omega
  rw [cfActualArcFixedColourWeight31,cfActualArcFixedColourWeight31,hc,
    cfActualArcOrderedValue_swap31 P x a f l r]
  rw [smul_smul (Weight.χ k (E (l++a::f::r))) (Weight.χ k (cfActualArcShared31 a.1 f.1 a.2 f.2)),
    ← Weight.sign_sum,hχ,neg_smul,smul_neg]

#print axioms cfActualArcFixedColourWeight_read31
#print axioms cfActualArcFixedColourWeight_swap31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
