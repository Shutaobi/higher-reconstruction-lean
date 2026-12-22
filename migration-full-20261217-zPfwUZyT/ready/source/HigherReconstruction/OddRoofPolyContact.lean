import HigherReconstruction.OddRoofPolyComponents
/-! A common scalar convention, same normalization and same comparison
map at both ends. Neither the higher angular formulas nor injectivity
on connected components are postulated to follow from HKR₁. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))


open LinearRoof DiscChart.Weight PolyComparison
variable (P : Palette k I) (R : Palette k J)
  (N : Graph.Network P) (Y : Graph.Network R) (Z : Graph.Network P)
  {F : List (E P) → Letters k (E R)}
  {o : Labels I} {W : ℕ}
  {f : MvPowerSeries I k} {h : MvPowerSeries J k}

theorem manuscript_contact (hW : 1 < W)
    (path : Connected o W (source f) (source (normalized L h))) :
    Polar.Contact f h := by
  have e := path.scalar hW
  rw [source_H,source_H] at e
  exact signed_path_contact L hW e

theorem unsigned_contact (hW : 1 < W)
    (path : Connected o W (pureU f) (pureU (normalized L h))) :
    Polar.Contact f h := by
  have e := path.scalar hW
  rw [pure_H,pure_H] at e
  exact path_contact L hW e

theorem via_components (Q : Comparison P o W) (inj : Function.Injective Q.pi₀)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (f₃ : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (h₃ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (qn : Q.vertex (source f) = evenPoint P N)
    (qz : Q.vertex (source (normalized L h)) = evenPoint P Z)
    (comp : Joined P .even (W:ℤ) (evenPoint P N) (evenPoint P Z)) :
    Polar.Contact f h := by
  have hW : 3 < W := by omega
  apply manuscript_contact L (o:=o) (W:=W) (by omega)
  exact Q.reflects inj (source_point o hW f₃)
    (source_point o hW (normalized_order L h₃)) qn qz comp

theorem direct_contact (smith : SmithMark.Corollary310 P)
    (a : Unary.Taylor.Input P.evenFrame R.evenFrame F (operations P N false) (operations R Y false))
    (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)
    (Q : Comparison P o W) (inj : Function.Injective Q.pi₀)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ)) (s : ParitySquare P N)
    (f₃ : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (h₃ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (y : Y.HKR₁ h) (z : Z.HKR₁ (normalized a.even.toStrict h)) (zs : ParitySquare P Z)
    (qn : Q.vertex (source f) = evenPoint P N)
    (qz : Q.vertex (source (normalized a.even.toStrict h)) = evenPoint P Z) :
    Polar.Contact f h :=
  via_components a.even.toStrict P N Z Q inj large f₃ h₃ qn qz
    (direct_substituted P R N Y Z smith a strict large s h₃ y z zs)

theorem signed_contact (smith : SmithMark.Corollary310 P)
    (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
    (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)
    (dr : DRComponentInput k I)
    (Q : Comparison P o W) (inj : Function.Injective Q.pi₀)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ)) (s : ParitySquare P N)
    (f₃ : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (h₃ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (y : Y.HKR₁ h)
    (z : Z.HKR₁ (((lambda a.odd.toStrict)⁻¹^2).val • DiscChart.changeVars (oddGL a.odd.toStrict) h))
    (zs : ParitySquare P Z)
    (qn : Q.vertex (source f) = evenPoint P N)
    (qz : Q.vertex (source (((lambda a.odd.toStrict)⁻¹^2).val •
        DiscChart.changeVars (oddGL a.odd.toStrict) h)) = evenPoint P Z) :
    Polar.Contact f h := by
  rw [← signed_substitution] at qz
  exact via_components (downstairs a.odd.toStrict) P N Z Q inj large f₃ h₃ qn qz
    (signed_substituted P R N Y Z smith a strict dr large s h₃ y z zs)

#print axioms manuscript_contact
#print axioms unsigned_contact
#print axioms via_components
#print axioms direct_contact
#print axioms signed_contact
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
