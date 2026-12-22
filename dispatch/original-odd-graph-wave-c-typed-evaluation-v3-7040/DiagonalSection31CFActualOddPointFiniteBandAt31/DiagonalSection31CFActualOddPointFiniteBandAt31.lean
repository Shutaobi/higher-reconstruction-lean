import HigherReconstruction.DiagonalSection31CFActualEvenPointFiniteBand31
import HigherReconstruction.DiagonalSection31CFActualGridAggregateOddColumn31
import HigherReconstruction.DiagonalSection31CFActualFixedGridRepeatBand31
import HigherReconstruction.DiagonalSection31CFActualOriginalOddGridTail31
import HigherReconstruction.DiagonalSection31CFActualDoubleNativeMove31

/-! For the SAME finite band used on the whole integral even grid,
the actual normalized odd scalar row and the frozen odd graph lift
have the same coefficient at each originally allowed Laurent label.
This compares graph rows, not arbitrary cochains in the kernel. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators



open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.OddRoof.Taylor.Prism (cutoff)
open scoped Classical


open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical

theorem printedCFActualOddPointFiniteBandAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (f : MvPowerSeries I k) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (m : ℕ) (w : List (E P)) (y : E P) :
    let C := Cubic.selected A o P
    let N := (C.geometry.family P).actual f
    (((Nat.factorial (m+1):k)⁻¹) •
      Grid.extend hW (printedCFOriginalGridTable31 A o P true)
        (List.replicate (m+1) (1,HigherReconstruction.OddRoof.DiscChart.Weight.source f))) w
        (y.1,2*y.2+charge true w) =
      printedCFOriginalGraphLiftRow31 P N true m w (y.1,2*y.2+charge true w) := by
  intro C N
  let x : HigherReconstruction.ContactFormal.Series.Poly k I := HigherReconstruction.OddRoof.DiscChart.Weight.source f
  let s : k := (Nat.factorial (m+1):k)⁻¹
  let b := cutoff I W 1 w.length
  let B := Grid.keys I hW 1 b
  let z : E P := (y.1,2*y.2+charge true w)
  let L := printedCFOriginalGraphCountRow31 P N m
  let U := move false P.g (origin P.g w+1) (L (w.map Prod.fst))
  let u : Fin w.length → k := fun i => ((w.get i).2:k)/2
  let F := printedCFAggregateTaylorColumn31 A o P B x m (fun i => (w.get i).1) y
  have hE : s • F = MvPolynomial.C (U y) :=
    printedCFActualEvenPointFiniteBand31 A o P hW h3 f hf m w y (b:=b) le_rfl
  have hU : s * MvPolynomial.eval u F = U y := by
    let Ev : MvPolynomial (Fin w.length) k →ₐ[k] k := MvPolynomial.aeval u
    have e : Ev (s • F) = Ev (MvPolynomial.C (U y)) := congrArg Ev hE
    rw [map_smul,smul_eq_mul] at e
    change s * MvPolynomial.eval u F = MvPolynomial.eval u (MvPolynomial.C (U y)) at e
    rwa [MvPolynomial.eval_C] at e
  have hB0 : Grid.extend hW (printedCFOriginalGridTable31 A o P true) (List.replicate (m+1) (1,x)) w =
      Grid.quad B x (m+1) (fun js => printedCFOriginalGridTable31 A o P true js w) :=
    Grid.fixedRepeatQuad31 hW (printedCFOriginalOddGridGuard31 A o P W) x (m+1) w (m:=b) le_rfl
  have hQuadMap := Grid.quad_map B x (m+1)
    (Finsupp.lapply z : Letters k (E P) →ₗ[k] k) (fun js => printedCFOriginalGridTable31 A o P true js w)
  change Grid.quad B x (m+1) (fun js => printedCFOriginalGridTable31 A o P true js w z) =
    (Grid.quad B x (m+1) (fun js => printedCFOriginalGridTable31 A o P true js w)) z at hQuadMap
  have hB : Grid.extend hW (printedCFOriginalGridTable31 A o P true) (List.replicate (m+1) (1,x)) w z =
      Grid.quad B x (m+1) (fun js => printedCFOriginalGridTable31 A o P true js w z) :=
    (congrArg (fun C₀ : Letters k (E P) => C₀ z) hB0).trans hQuadMap.symm
  have hQ : Grid.quad B x (m+1) (fun js => printedCFOriginalGridTable31 A o P true js w z) =
      koszulSign k (cross true P.g w)*MvPolynomial.eval u F :=
    printedCFAggregateTaylorOddAt31 A o P B x m w y
  have hd : double U = move true P.g (origin P.g w+1) (L (w.map Prod.fst)) :=
    printedCFDoubleNativeMove31 P.g _ _ (fun a ha =>
      printedCFOriginalGraphCountParity31 P N m (w.map Prod.fst) a ha)
  have hLift : printedCFOriginalGraphLiftRow31 P N true m w =
      koszulSign k (cross true P.g w) • shift (charge true w) (double U) := by
    rw [printedCFOriginalGraphLiftRow31,lift,degree_wt,hd]
    have e : origin P.g w+charge true w+1 = (origin P.g w+1)+step true*charge true w := by
      simp only [step,one_mul]
      omega
    rw [e,shift_move]
  have hi : Function.Injective (fun a : E P => (a.1,a.2+charge true w)) := by
    intro a b e
    change (a.1,a.2+charge true w) = (b.1,b.2+charge true w) at e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (add_right_cancel e.2)
  have hj : Function.Injective (fun a : E P => (a.1,2*a.2)) := by
    intro a b e
    change (a.1,2*a.2) = (b.1,2*b.2) at e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (by have h' := e.2; omega)
  have hr : shift (charge true w) (double U) z = U y := by
    have hs : shift (charge true w) (double U) z = double U (y.1,2*y.2) := by
      simpa only [z,HigherReconstruction.Characteristic.Unfold.shift,Finsupp.lmapDomain_apply]
        using Finsupp.mapDomain_apply hi (double U) (y.1,2*y.2)
    have ht : double U (y.1,2*y.2) = U y := by
      simpa only [HigherReconstruction.Characteristic.Unfold.double,Finsupp.lmapDomain_apply]
        using Finsupp.mapDomain_apply hj U y
    exact hs.trans ht
  change s * Grid.extend hW (printedCFOriginalGridTable31 A o P true)
    (List.replicate (m+1) (1,x)) w z = _
  rw [hB,hQ,hLift,Finsupp.smul_apply,smul_eq_mul,hr,← hU]
  ring

#print axioms printedCFActualOddPointFiniteBandAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
