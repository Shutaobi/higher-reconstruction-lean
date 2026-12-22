import HigherReconstruction.DiagonalSection31CFActualOriginalEvenPointRow31
import HigherReconstruction.DiagonalSection31CFActualGridAggregateEvenColumn31
import HigherReconstruction.OddRoofGridBand

/-! Use one actual finite band for ALL integral assignments on the
held exterior word, not a band which may grow with its periods.
The resulting normalized scalar polynomial equals the original
even lifted graph row. -/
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

theorem printedCFActualEvenPointFiniteBand31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (f : MvPowerSeries I k) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (m : ℕ) (w : List (E P)) (y : E P) {b : ℕ} (hb : cutoff I W 1 w.length ≤ b) :
    let C := Cubic.selected A o P
    let N := (C.geometry.family P).actual f
    let F := printedCFAggregateTaylorColumn31 A o P (Grid.keys I hW 1 b)
      (HigherReconstruction.OddRoof.DiscChart.Weight.source f) m (fun i => (w.get i).1) y
    ((Nat.factorial (m+1):k)⁻¹) • F =
      MvPolynomial.C (move false P.g (origin P.g w+1)
        (printedCFOriginalGraphCountRow31 P N m (w.map Prod.fst)) y) := by
  intro C N F
  let x : HigherReconstruction.ContactFormal.Series.Poly k I := HigherReconstruction.OddRoof.DiscChart.Weight.source f
  let s : k := (Nat.factorial (m+1):k)⁻¹
  let a : Fin w.length → P.S := fun i => (w.get i).1
  let L := printedCFOriginalGraphCountRow31 P N m
  let U := move false P.g (origin P.g w+1) (L (w.map Prod.fst))
  apply sub_eq_zero.mp
  apply nat_grid
  intro q
  let e : Fin w.length → ℤ := fun i => (q i:ℤ)
  let r : ℤ := ∑ i,e i
  let v : List (E P) := List.ofFn (fun i => (a i,e i))
  let z : E P := (y.1,y.2+r)
  have hv : v.map Prod.fst = w.map Prod.fst := by
    simpa only [v,a,List.map_ofFn,Function.comp_def] using
      congrArg (List.map Prod.fst) (List.ofFn_get w)
  have hs : (v.map Prod.snd).sum = r := by
    simp only [v,r,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  have hc : cutoff I W 1 v.length ≤ b := by simpa only [v,List.length_ofFn] using hb
  have hQ := printedCFAggregateTaylorEvenAt31 A o P (Grid.keys I hW 1 b) x m a e y
  rw [printedCFOriginalGridTable_even31] at hQ
  change Grid.quad (Grid.keys I hW 1 b) x (m+1) (fun js => C.map js v z) =
    MvPolynomial.eval (fun i => (e i:k)) F at hQ
  have hB0 : (C.flow hW).U (List.replicate (m+1) (1,x)) v =
      Grid.quad (Grid.keys I hW 1 b) x (m+1) (fun js => C.map js v) :=
    Grid.repeat_quad hW x (C.certified W) (m+1) v hc
  have hQuadMap := Grid.quad_map (Grid.keys I hW 1 b) x (m+1)
    (Finsupp.lapply z : Letters k (E P) →ₗ[k] k) (fun js => C.map js v)
  change Grid.quad (Grid.keys I hW 1 b) x (m+1) (fun js => C.map js v z) =
    (Grid.quad (Grid.keys I hW 1 b) x (m+1) (fun js => C.map js v)) z at hQuadMap
  have hB : (C.flow hW).U (List.replicate (m+1) (1,x)) v z =
      Grid.quad (Grid.keys I hW 1 b) x (m+1) (fun js => C.map js v z) :=
    (congrArg (fun B : Letters k (E P) => B z) hB0).trans hQuadMap.symm
  have hm := congrArg (fun V : Arrays P => V v z)
    (printedCFOriginalEvenPointRow31 A o P hW h3 f hf m)
  change s*((C.flow hW).U (List.replicate (m+1) (1,x)) v z) =
    lift false P.g P.g 1 L v z at hm
  have hL : lift false P.g P.g 1 L v = HigherReconstruction.Characteristic.Unfold.shift r U := by
    rw [lift_even,hv,hs,lift_plain]
    rfl
  have hi : Function.Injective (fun x : E P => (x.1,x.2+r)) := by
    intro c d he
    change (c.1,c.2+r) = (d.1,d.2+r) at he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.1 (add_right_cancel he.2)
  have hZ : HigherReconstruction.Characteristic.Unfold.shift r U z = U y := by
    simpa only [z,HigherReconstruction.Characteristic.Unfold.shift,Finsupp.lmapDomain_apply]
      using Finsupp.mapDomain_apply hi U y
  rw [hL,hZ,hB,hQ] at hm
  let Ev : MvPolynomial (Fin w.length) k →ₐ[k] k :=
    MvPolynomial.aeval (fun i => (e i:k))
  change Ev (s • F-MvPolynomial.C (U y)) = 0
  rw [map_sub,map_smul,smul_eq_mul]
  change s * MvPolynomial.eval (fun i => (e i:k)) F -
    MvPolynomial.eval (fun i => (e i:k)) (MvPolynomial.C (U y)) = 0
  rw [MvPolynomial.eval_C,hm,sub_self]

#print axioms printedCFActualEvenPointFiniteBand31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
