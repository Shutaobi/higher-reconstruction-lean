import HigherReconstruction.DiagonalMoritaImage
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T
open DiagonalBar (Co symbol)
open DiagonalBar.Ordered (exacts insert_symbol homotopy_exact)
variable [CharZero k] {x y : L k T} {r t : ℤ} {f : Co k (Index k T)}
namespace Chart
variable (C : Chart T b)
variable {J₀ : Type v} [Fintype J₀] [DecidableEq J₀] {U : Finset J₀}
open GeneratorAction Keller
open Keller.Restriction
universe c d
variable {D₀ : Type c} [CategoryTheory.Category.{d} D₀] [CategoryTheory.Preadditive D₀]
  {D : Triangles D₀} {X Y : D₀} {A : Ambient k D}
  {b' : J₀ → P k J₀} (C' : Chart U b') (M : Restriction A b X) (N : Restriction A b' Y)
  (hM : Keller46 M) (hN : Keller46 N)
open DiagonalBar.Crossing.Two (Cocycle)
set_option maxRecDepth 4500


open PointRecovery PointRecovery.Morita DiagonalPowerBoxes Hyper
open Characteristic.Upper (Endk Retract)
universe w z
variable {J : Type w} {J' : Type z} [Fintype J] [Fintype J']
    {y w : J → I} {y' w' : J' → J₀} {a : Option I} {a' : Option J₀}
    (B : Blocks T b y w) (B' : Blocks U b' y' w')



variable (σ : Scalars N) (nF : PointRecovery.Corner.Normal a y w b)
    (nG : PointRecovery.Corner.Normal a' y' w' b')
set_option maxHeartbeats 1800000

include nF nG in
theorem image_recognition {W : Potential k T} (L : Image C C' M N σ W)
    (splitL : Retracts L.target.V (PointRecovery.point C'.hb)) :
    Zigzag (primitiveEnd B C.hb) (primitiveEnd B' C'.hb) := by
  let O := C.change W
  let S := B.twistedSplit C.hb O (-1)
  obtain ⟨Z',F'⟩ := L.enhancement (B.primitiveTwist C.hb O (-1)) S
  have h := twist_link B C.hb O (-1)
  have hB := primitive_local B C.hb C.ad nF C.clean.2
  have hB' := primitive_local B' C'.hb C'.ad nG C'.clean.2
  exact compare_at_point (I:=J₀) (t:=curvature C'.F)
    (T:=Z') (L:=L.target.V) (K₀:=PointRecovery.point C'.hb) (P₀:=B'.primitive C'.hb)
    (U₀:=B.primitiveTwist C.hb O (-1)) (V₀:=C.twist W) (W₀:=B.primitive C.hb)
    (algebraMap k (R k I)) S h F' hB hB' splitL (B'.generated C'.hb)

include nF nG hM hN in
theorem recognize (h : C.Realized C' M N σ) :
    Zigzag (primitiveEnd B C.hb) (primitiveEnd B' C'.hb) := by
  obtain ⟨W,e⟩ := C.target_add C' M N hM hN σ
  obtain ⟨L⟩ := h W (C.generated W)
  exact C.image_recognition C' M N B B' σ nF nG L (e L.obj L.pairAction L.target L.minimal)

/- Proposition 2.5, with the literal printed E₁₁ product on both sides.
Neither omitted-variable rank equality, a twisted representative, nor
primitive compatibility is supplied. -/
include nF nG hM hN in
theorem proposition25 (h : C.Realized C' M N σ) :
    Zigzag (B.ordinaryP C.ad (fun _ => false)).algebra
      (B'.ordinaryP C'.ad (fun _ => false)).algebra := by
  have z := C.recognize C' M N hM hN B B' σ nF nG h
  have l := B.paperIso C.hb C.ad
  have r := B'.paperIso C'.hb C'.ad
  exact (Zigzag.right l.arrow l.quasi).symm.trans (z.trans (Zigzag.right r.arrow r.quasi))

#print axioms image_recognition
#print axioms recognize
#print axioms proposition25
#check proposition25
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
