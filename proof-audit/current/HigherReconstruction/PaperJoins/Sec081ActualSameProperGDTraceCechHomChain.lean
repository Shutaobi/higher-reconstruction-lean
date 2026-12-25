import HigherReconstruction.PaperJoins.Sec081ActualLiteralKMCrepancyNamedDualityReader
import HigherReconstruction.PaperJoins.Sec081CommonActualGDComparisons
import Mathlib.CategoryTheory.Linear.Basic

/-! Separate the affine derived-End read and the ordinary same-site
trace-Cech read from proper duality. Neither side contains an upper shriek
or a crepancy hypothesis. Adjunction and the independently derived
structure-object trivialization are used in the middle, so no comparison
from base Ext directly to the site's Cech groups is a field. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u v w
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

/-- Postcomposition with an actual iso on the *same* Hom space. -/
def nativeActualGDPostIsoEquiv81 {C : Type v} [Category.{w} C]
    (E U V : C) (i : U ≅ V) : (E ⟶ U) ≃ (E ⟶ V) where
  toFun f := f ≫ i.hom
  invFun g := g ≫ i.inv
  left_inv f := by simp
  right_inv g := by simp

/-- The zero-degree case retains the actual scalar actions. -/
def nativeActualGDPostIsoLinear81 {R : Type u} [CommRing R]
    {C : Type v} [Category.{w} C] [Preadditive C] [Linear R C]
    (E U V : C) (i : U ≅ V) : (E ⟶ U) ≃ₗ[R] (E ⟶ V) where
  toEquiv := nativeActualGDPostIsoEquiv81 E U V i
  map_add' f g := by change (f+g) ≫ i.hom = f ≫ i.hom + g ≫ i.hom; simp
  map_smul' r f := by change (r • f) ≫ i.hom = r • (f ≫ i.hom); simp

variable {Y X : Scheme.{u}} (f : X ⟶ Y)
variable (Yq : NativeActualSchemeQCReadForDuality81.{u,v,w} Y)
  (Xq : NativeActualSchemeQCReadForDuality81.{u,v,w} X)
variable (G : NativeActualNamedProperShriekRead81 f Yq Xq)
variable {R : Type u} [CommRing R]
variable [Preadditive Yq.QC] [Linear R Yq.QC]
variable [Preadditive Xq.QC] [Linear R Xq.QC]
variable {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}
variable (P : NativeActualCechLocalizedFaces U T)
variable (a : R →+* chartRing (⊤ : X.Opens))
open NativeActualCechLocalizedFaces

/-- The genuine internal End(T) and its original affine restriction
reading. Standard internal-Hom and affine-Cech comparison identify this
operand; the local section maps and face reads bind it to the same
chosen T rather than an unrelated vector bundle. -/
structure NativeActualGDTraceEndOperand81 where
  E : NativeActualQCModules X
  chart : ∀ s : Finset (Fin m), s.Nonempty →
    (chartSections (nativeAtlasFiniteIntersection U s) E.obj) ≃ₗ[
      X.presheaf.obj (op (nativeAtlasFiniteIntersection U s))] NativeActualCechEndSlot U T s
  natural : ∀ {s t : Finset (Fin m)} (hs : s.Nonempty) (ht : t.Nonempty)
      (h : s ⊆ t) (z : chartSections (nativeAtlasFiniteIntersection U s) E.obj),
    chart t ht (nativeActualSectionsRestriction (nativeAtlasFiniteIntersection U s)
      (nativeAtlasFiniteIntersection U t) (nativeAtlasFiniteIntersection_subset U h)
      E.obj z) = (P.face hs h).map (chart s hs z)

/-- Standard affine target comparisons on R f_* End(T) under its
already checked augmented row, and ordinary affine-Cech comparison on
the actual dual End(T) sheaf. The linearized zero-degree Hom adjunction
is required to read the actual adjunction, not another comparison.
Only the component shift of the derived exceptional inverse image
at O_Y is needed in each degree; this is separate from crepancy. -/
structure NativeActualProperEndZeroGDReads81 where
  op : NativeActualGDTraceEndOperand81 P
  baseZero :
    letI := nativeActualGlobalEndBaseAlgebra a T
    nativeActualOriginalAugmentedRow P a →
      Module.Dual R (End T) ≃ₗ[R] (G.push.obj (Xq.read.degree.obj op.E) ⟶ Yq.O)
  sourceZero :
    letI : ∀ s,Module R (NativeActualCechCovectorSlot U T s) :=
      fun s => nativeActualCechCovectorBaseModule a U T s
    (Xq.read.degree.obj op.E ⟶ Xq.O) ≃ₗ[R] ↥(P.actualDualZeroCycles a)
  adjZero : (G.push.obj (Xq.read.degree.obj op.E) ⟶ Yq.O) ≃ₗ[R]
      (Xq.read.degree.obj op.E ⟶ G.upper.obj Yq.O)
  adjZeroRead : ∀ z, adjZero z = G.rightAdjoint.homEquiv _ _ z

namespace NativeActualProperEndZeroGDReads81
variable {f Yq Xq G P a}
variable (D : NativeActualProperEndZeroGDReads81 f Yq Xq G P a)
include D in
/-- Composes the two independent model reads across actual proper GD,
using the actual crepancy iso at exactly its right-adjoint object. -/
theorem zeroRead (row : nativeActualOriginalAugmentedRow P a)
    (crep : G.upper.obj Yq.O ≅ Xq.O) :
    P.ActualGlobalDualityZeroRead81 a := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s,Module R (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  exact ⟨(D.baseZero row).trans (D.adjZero.trans
    ((nativeActualGDPostIsoLinear81 (R:=R) (Xq.read.degree.obj D.op.E) _ _ crep).trans D.sourceZero))⟩

#print axioms nativeActualGDPostIsoEquiv81
#print axioms nativeActualGDPostIsoLinear81
#print axioms NativeActualProperEndZeroGDReads81.zeroRead
end NativeActualProperEndZeroGDReads81

variable [IsNoetherianRing R]
structure NativeActualProperEndIndependentGDReads81
    (fin : letI := nativeActualGlobalEndBaseAlgebra a T; Module.Finite R (End T))
    extends NativeActualProperEndZeroGDReads81 f Yq Xq G P a where
  basePositive :
    letI := nativeActualGlobalEndBaseAlgebra a T
    letI := fin
    nativeActualOriginalAugmentedRow P a →
      ∀ n : ℕ, Depth.Trace.cochain R n (End T) ≃
        (G.push.obj (Xq.read.degree.obj op.E) ⟶ (Yq.read.shift (n+1:ℤ)).obj Yq.O)
  sourcePositive : ∀ n : ℕ,
    (Xq.read.degree.obj op.E ⟶ (Xq.read.shift (n+1:ℤ)).obj Xq.O) ≃
      P.NativeActualSignedTracePositiveCoh81 a n
  shiftUnit : ∀ n : ℤ, G.upper.obj ((Yq.read.shift n).obj Yq.O) ≅
      (Xq.read.shift n).obj (G.upper.obj Yq.O)
namespace NativeActualProperEndIndependentGDReads81
variable {f Yq Xq G P a}
variable {fin : letI := nativeActualGlobalEndBaseAlgebra a T; Module.Finite R (End T)}
variable (D : NativeActualProperEndIndependentGDReads81 f Yq Xq G P a fin)
include D in
theorem positiveRead (row : nativeActualOriginalAugmentedRow P a)
    (crep : G.upper.obj Yq.O ≅ Xq.O) :
    P.NativeActualPositiveGrothendieckDualityInput81 a fin := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := fin
  intro n
  let k : ℤ := n+1
  let z := (D.shiftUnit k).trans ((Xq.read.shift k).mapIso crep)
  let a0 := G.rightAdjoint.homEquiv (Xq.read.degree.obj D.op.E) ((Yq.read.shift k).obj Yq.O)
  exact ⟨(D.basePositive row n).trans (a0.trans
    ((nativeActualGDPostIsoEquiv81 (Xq.read.degree.obj D.op.E) _ _ z).trans (D.sourcePositive n)))⟩

#print axioms NativeActualProperEndIndependentGDReads81.positiveRead
end NativeActualProperEndIndependentGDReads81
end HigherReconstruction.D5ActualAffine
end
