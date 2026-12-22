import HigherReconstruction.DiagonalAngularStarDivisor
import HigherReconstruction.DiagonalAngularStarCharts
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace Occurrence
variable {P : Palette k I} {j : Weight.Key I} {G : Decorated P 0 n}

def action (G : Decorated P 0 n) (v : Vertex 0 n → P.S) (x : Inputs (Vertex 0 n) k I) :=
  G.prefactor v • Laurent.wedge P G.flags G.order x

variable [LinearOrder K] (μ : Measure K k 0 n)

theorem scaled (h : Normalized μ) (e : G ∈ distinctStars P o j n)
    (v : Vertex 0 n → P.S) (x : Inputs (Vertex 0 n) k I) :
    (G.packet μ).apply P v x = (n.factorial:k)⁻¹ • action G v x := by
  have d : G.toGraph = graph n :=
    congrArg Decorated.toGraph (raw_fixed o (j:=j) (List.mem_toFinset.mp e))
  change (μ.weight G.toGraph * G.prefactor v) • Laurent.wedge P G.flags G.order x = _
  rw [d,(weight μ).trans h,action,smul_smul]

theorem collapse (h : Normalized μ) (hj : Weight.arity j.s j.e.degree = (n:ℤ))
    (v : Vertex 0 n → P.S) (x : Inputs (Vertex 0 n) k I) :
    evaluate μ (raw P o j.s j.e n) v x =
      ((distinctStars P o j n).card:k)⁻¹ •
        ∑ G ∈ distinctStars P o j n, action G v x := by
  rw [evaluate,combine,List.map_map,grouped P o j]
  have s := Finset.sum_congr (s₁:=distinctStars P o j n) rfl
    (fun G e => scaled o μ h e v x)
  change multiplicity j •
    (∑ G ∈ distinctStars P o j n, (G.packet μ).apply P v x) = _
  rw [s,← Finset.smul_sum,← Nat.cast_smul_eq_nsmul k,smul_smul,cancel P o j hj]

variable (C : Motion.Charts K P)

theorem chart_collapse (j : Weight.Key I) (hj : Weight.arity j.s j.e.degree = (n:ℤ))
    (w : Fin n → E P) :
    C.map [j] (List.ofFn w) =
      P.basic.repr (((distinctStars P C.labels j n).card:k)⁻¹ •
        ∑ G ∈ distinctStars P C.labels j n, action G (signs P w)
          (sample C.labels (fun _ => j) w)) := by
  have a := first_read P C.labels (fun _ : Fin 1 => j) w _ (C.measure.normalized n)
  rw [mixed,raw_rows,collapse C.labels _ (C.measure.normalized n) (j:=j) hj] at a
  rw [singleton_map]
  exact a.symm

theorem chart_occurrences (j : Weight.Key I) (G : Atom P (fun _ : Fin 1 => j) n) :
    ∃! π : Equiv.Perm (Slot 0 n),
      shifted π = G.val.toGraph ∧
      let H := permute G.val π.symm
      let L := (C.program.mixed.rows (b:=0) (fun _ => j) n).map Subtype.val
      H.toGraph = graph n ∧ H.incomingOrder = inputs n ∧
      L.count (canonical P C.labels j H) = multiplicity j ∧
      L.count H = if Conventions P C.labels j H then multiplicity j else 0 := by
  have hl : (C.program.mixed.rows (b:=0) (fun _ => j) n).map Subtype.val =
      raw P C.labels j.s j.e n :=
    raw_rows P C.labels (fun _ : Fin 1 => j) n
  rw [hl]
  exact orientation C.labels G.property

#print axioms scaled
#print axioms collapse
#print axioms chart_collapse
#print axioms chart_occurrences
end Occurrence

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

