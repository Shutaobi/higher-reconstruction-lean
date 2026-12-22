import HigherReconstruction.DiagonalAngularStarWeighted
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
variable [LinearOrder K] {P : Palette k I} {j : Weight.Key I}
  (C : Motion.Charts K P) {G : Decorated P 0 n} {π : Equiv.Perm (Slot 0 n)}

/-- The scalar for the input actually being evaluated, before multiplying
the packet by the normalized volume. The occurrence flags are first read
in the unique outgoing order pointing to ground slots 0,...,n-1. -/
def orientedScalar (j : Weight.Key I) (H : Decorated P 0 n) (w : Fin n → E P) : k :=
  Weight.χ k (Cut.reorderEuler o j) * koszulSign k (Tau.original (aero j).1
    (Tau.flags P H) (fun i => Taylor.internal P false (w i)))

theorem canonical_scalar (b : Binding (fun _ => j) G) (w : Fin n → E P) :
    (canonical P C.labels j G).prefactor (signs P w) =
       orientedScalar C.labels j G w := by
  have h := canonical_present C.labels b
  have hl : (C.program.mixed.rows (b:=0) (fun _ => j) n).map Subtype.val =
      raw P C.labels j.s j.e n :=
    raw_rows P C.labels (fun _ : Fin 1 => j) n
  rw [← hl] at h
  have e := (packet_map C j w _ h).2
  rw [canonical,Tau.read_flags] at e
  exact e

omit [CharZero k] in
theorem forced_flags (h : G.toGraph = graph n) (b : Binding (fun _ => j) G) :
    G.flags = (canonical P o j G).flags := by
  have l : G.label = (canonical P o j G).label := funext (colours b)
  have d : G.incomingOrder = (canonical P o j G).incomingOrder := forced_inputs h
  funext t
  rw [Decorated.flags,Decorated.flags,l,d]

/-- Pointwise packet comparison. No agreement on arbitrary fake sign
assignments is needed, only the published sign on this ground word. -/
theorem chart_read (b : Binding (fun _ => j) G) (h : shifted π = G.toGraph)
    (w : Fin n → E P) (x : Inputs (Vertex 0 n) k I)
    (q : G.order = vertexOrder n)
    (p : (Equiv.Perm.sign π.symm : ℤ) * G.prefactor (signs P w) =
      orientedScalar C.labels j (permute G π.symm) w) :
    (G.packet (C.measure.volumes 0 n)).apply P (signs P w) x =
      (n.factorial:k)⁻¹ •
        (orientedScalar C.labels j (permute G π.symm) w • Laurent.wedge P
          (canonical P C.labels j (permute G π.symm)).flags (vertexOrder n) x) := by
  have a := align π h
  have r := permute_binding G π.symm b
  have f := forced_flags C.labels a r
  have d : (permute G π.symm).order = vertexOrder n := q
  have s : (permute G π.symm).prefactor (signs P w) =
      orientedScalar C.labels j (permute G π.symm) w := p
  rw [← C.measure.permute_packet G π.symm]
  change ((C.measure.volumes 0 n).weight (permute G π.symm).toGraph *
      (permute G π.symm).prefactor (signs P w)) • Laurent.wedge P
        (permute G π.symm).flags (permute G π.symm).order x = _
  rw [a,(weight _).trans (C.measure.normalized n),s,f,d,smul_smul]

/-- Oriented evaluation of the actual chart *over distinct words* with
the original tau signs, including nullary and mismatched arities. -/
theorem chart_formula (j : Weight.Key I) (w : Fin n → E P) :
    C.map [j] (List.ofFn w) =
      P.basic.repr (((distinctStars P C.labels j n).card:k)⁻¹ •
        ∑ H ∈ distinctStars P C.labels j n, orientedScalar C.labels j H w •
          Laurent.wedge P H.flags (vertexOrder n) (sample C.labels (fun _ => j) w)) := by
  by_cases hj : Weight.arity j.s j.e.degree = (n:ℤ)
  · rw [chart_collapse C j hj]
    congr 2
    apply Finset.sum_congr rfl
    intro H hH
    have hl : (C.program.mixed.rows (b:=0) (fun _ => j) n).map Subtype.val =
        raw P C.labels j.s j.e n :=
      raw_rows P C.labels (fun _ : Fin 1 => j) n
    have d := List.mem_toFinset.mp hH
    have a : H.order = vertexOrder n :=
      congrArg Decorated.order (raw_fixed C.labels (j:=j) d)
    rw [← hl] at d
    rw [action,a,(packet_map C j w H d).2]
    rfl
  · have he : distinctStars P C.labels j n = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro H hH
      exact hj (length (j:=j)
        (bound P C.labels (fun _ => j) H (List.mem_toFinset.mp hH)))
    rw [he,Finset.sum_empty,smul_zero,map_zero,singleton_map]
    ext z
    by_contra hz
    have e := (Cut.singleton_support P C.labels j (i:=z) (w:=List.ofFn w)
      (Finsupp.mem_support_iff.mpr hz)).1
    rw [List.length_ofFn] at e
    exact hj e

#print axioms chart_formula
#print axioms canonical_scalar
#print axioms forced_flags
#print axioms chart_read
end Occurrence

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

