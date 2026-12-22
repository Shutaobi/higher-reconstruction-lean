import HigherReconstruction.DiagonalDirectCut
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
universe u
variable {k : Type u} {I : Type u} [Field k] [Fintype I] [DecidableEq I]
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
variable {J₀ : Type u} [Fintype J₀] [DecidableEq J₀] {U : Finset J₀}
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


variable (nF : PointRecovery.Corner.Normal a y w b)
    (nG : PointRecovery.Corner.Normal a' y' w' b')
    (δ : DiagonalScalars C' N C'.thick)
set_option maxHeartbeats 1800000
open HigherReconstruction.Periodic (Cat)
variable {O O' : Type (u+1)}
  {L : Periodic.Cat.{u} O} {L' : Periodic.Cat.{u} O'}
  [Periodic.Cat.Enriched k L] [Periodic.Cat.Enriched k L']
  (Z : Periodic.Cat.DG k L) (Z' : Periodic.Cat.DG k L') (K : O) (K' : O')
  (sourceMF : Route C.geometry (Z.full (L.thickOf K)).world.enhancement)
  (targetMF : Route C'.geometry (Z'.full (L'.thickOf K')).world.enhancement)


variable (E : KellerArrow b b') (Γ : Character C) (Γ' : Character C')
    (d : C.PairNatural Γ) (d' : C'.PairNatural Γ')
variable {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
    [_root_.Algebra k R₀] [_root_.Algebra k R₁]
    [IsNoetherianRing R₀] [IsNoetherianRing R₁]
    [IsLocalRing R₀] [IsLocalRing R₁]
    [FiniteDimensional k (R₀ ⧸ IsLocalRing.maximalIdeal R₀)]
    [FiniteDimensional k (R₁ ⧸ IsLocalRing.maximalIdeal R₁)]
    {η : Periodic.Cat.Rep k R₀ O} {η' : Periodic.Cat.Rep k R₁ O'}
    (g : η.Geometry L K) (g' : η'.Geometry L' K')

include nF nG d d' in
theorem proposition25_direct_full
    (p : Periodic.Cat.Path Z.world Z'.world)
    (h : C.CenterNatural C'
      ((sourceMF.trans (g.restricted g' p).route).trans targetMF.symm) E Γ Γ') :
    Zigzag (B.ordinaryP C.ad (fun _ => false)).algebra
      (B'.ordinaryP C'.ad (fun _ => false)).algebra :=
  C.proposition25_direct_cut C' B B' nF nG Z Z' K K'
    sourceMF targetMF E Γ Γ' d d' (g.restricted g' p) h

include nF nG d d' in
theorem proposition25_direct_nested {M₀ : O} {M₁ : O'}
    (non : ¬ Module.Free R₀ (η.T M₀)) (non' : ¬ Module.Free R₁ (η'.T M₁))
    (p : Periodic.Cat.Path (Z.full (L.thickOf M₀)).world (Z'.full (L'.thickOf M₁)).world)
    (h : C.CenterNatural C'
      ((sourceMF.trans (g.fromThick g' non non' p).route).trans targetMF.symm) E Γ Γ') :
    Zigzag (B.ordinaryP C.ad (fun _ => false)).algebra
      (B'.ordinaryP C'.ad (fun _ => false)).algebra :=
  C.proposition25_direct_cut C' B B' nF nG Z Z' K K'
    sourceMF targetMF E Γ Γ' d d' (g.fromThick g' non non' p) h

#print axioms proposition25_direct_full
#print axioms proposition25_direct_nested

end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
