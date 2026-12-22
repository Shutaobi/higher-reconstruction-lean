import HigherReconstruction.HRMarkedCFActualArcOrderedValues31
import HigherReconstruction.HRMarkedCFActualArcTauFixedEval31

/-! The exact fixed-colour parent coefficient separates the original
source-derivative occurrence, the genuine dynamic tensor sign and the
original ordered products of vertex-wise incoming derivatives. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison PolyComparison.Flow Grid.CFSource
open scoped BigOperators Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    {b m : ℕ}
set_option maxHeartbeats 1600000

def cfActualArcSites31 (l : List (CFActualColouredArc31 b m I)) : List (Axis b I) :=
  l.map fun a => (a.1.1,a.2)

def cfActualArcWordExponent31 (s : Axis b I → ℕ) (d : Vertex b m → ℤ) :
    List (CFActualColouredArc31 b m I) → ℤ
  | [] => 0
  | a::l => cfActualArcCrossSign31 a.1 a.2 s d +
      cfActualArcWordExponent31 (remaining s (a.1.1,a.2)) (cfActualArcBody31 a.1 a.2 d) l

theorem cfActualArcFixedBody_separate31 (P : Palette k I) (s : Axis b I → ℕ)
    (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I)
    (l : List (Arc b m)) (c : Fin l.length → Option I) :
    let L := cfActualArcColourWord31 l c
    cfActualArcFixedBody31 P s d x l c =
      (consume s (cfActualArcSites31 L):k) •
        Weight.χ k (cfActualArcWordExponent31 s d L) • cfActualArcOrderedValue31 P x L := by
  induction l generalizing s d x with
  | nil =>
    dsimp only [cfActualArcColourWord31]
    by_cases h : s=0 <;> simp [cfActualArcFixedBody31,cfActualArcSites31,consume,h,
      cfActualArcWordExponent31,Weight.χ,cfActualArcOrderedValue_nil31]
  | cons a l ih =>
    dsimp only [cfActualArcColourWord31]
    rw [cfActualArcFixedBody31,cfActualArcSites31,List.map_cons,consume,cfActualArcWordExponent31,
      cfActualArcOrderedValue_cons31,ih,Nat.cast_mul,Weight.sign_sum]
    simp only [cfActualArcSites31,smul_smul]
    congr 1
    ring

theorem cfActualTauArcFixed_separate31 (o : Weight.Labels I) (P : Palette k I)
    {s : Axis b I → ℕ} {d : Vertex b m → ℤ} {x : Inputs (Vertex b m) k I}
    (hs : Small s) (hx : Rated d x) (l : List (Arc b m)) (c : Fin l.length → Option I) :
    let L := cfActualArcColourWord31 l c
    finish (Relabel.project o) (cfActualTauArcFixed31 o (total s d) l c (encoded o s x)) =
      (consume s (cfActualArcSites31 L):k) •
        Weight.χ k (cfActualArcWordExponent31 s d L) • cfActualArcOrderedValue31 P x L := by
  exact (cfActualTauArcFixed_eval31 o P hs hx l c).trans (cfActualArcFixedBody_separate31 P s d x l c)

#print axioms cfActualArcFixedBody_separate31
#print axioms cfActualTauArcFixed_separate31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
