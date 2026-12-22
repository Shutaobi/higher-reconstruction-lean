import HigherReconstruction.DiagonalEnhancementPrimitive
import HigherReconstruction.DiagonalEnhancementCancellation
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




variable {P₀ : C.SpaceOf → Prop} {Q₀ : C'.SpaceOf → Prop}
    (S₀ : C.Support P₀) (r₀ : Route (C.context P₀) (C'.context Q₀))
    (W : Potential k T)
variable (nF : PointRecovery.Corner.Normal a y w b)
    (nG : PointRecovery.Corner.Normal a' y' w' b')
    (δ : DiagonalScalars C' N Q₀)
set_option maxHeartbeats 1800000

include nF nG hM hN in
theorem proposition25_supported (ρ : TwoRestriction C S₀ M (r₀.center ∘ δ.act)) :
    Zigzag (B.ordinaryP C.ad (fun _ => false)).algebra
      (B'.ordinaryP C'.ad (fun _ => false)).algebra := by
  obtain ⟨V,h⟩ := C.simultaneous_zero C' M N hM hN S₀ r₀ δ ρ
  exact C.primitive_of_zero C' B B' S₀ r₀ V nF nG h

/- The two supported enhanced models are compared independently with
the respective enhanced categories of perfect modules. Only the middle
arrow is the chosen dg Morita equivalence of the statement.
Keller's restriction theorem is not used to manufacture any enhancement. -/
include nF nG hM hN in
theorem proposition25_enhanced
    {E E' : Morita.Category.{u,max u v,(max u v)+1} k}
    (sourceMF : Route (C.context P₀) E)
    (F₀ : Route E E')
    (targetMF : Route (C'.context Q₀) E')
    (ρ : TwoRestriction C S₀ M
      (((sourceMF.trans F₀).trans targetMF.symm).center ∘ δ.act)) :
    Zigzag (B.ordinaryP C.ad (fun _ => false)).algebra
      (B'.ordinaryP C'.ad (fun _ => false)).algebra :=
  C.proposition25_supported C' M N hM hN B B' S₀
    ((sourceMF.trans F₀).trans targetMF.symm) nF nG δ ρ

#print axioms proposition25_supported
#print axioms proposition25_enhanced
#check proposition25_enhanced
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
