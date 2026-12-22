import HigherReconstruction.HHAngularCFIndex
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/- Independent first unit. Baseline project import only; no mathlib measure,
Star.Analytic, prior candidate, or cited result as an assumption. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeEdgeOrder31
variable {b m : ℕ}

/-- The coordinate order actually specified by CF, Appendix A.8, on the
section z₁=i: real and imaginary parts of each remaining aerial vertex,
then the ordered real points. Its underlying function is native position;
the unnumbered arc enumeration is never changed in this definition. -/
def cfChartOrder (b m : ℕ) : Slot b m ≃ Fin (2*b+m) := by
  let idx : Slot b m → Fin (2*b+m) := fun u => ⟨position u, by
    rcases u with ⟨i,_|_⟩ | j
    · have hi := i.isLt
      change 2*i.val < 2*b+m
      omega
    · have hi := i.isLt
      change 2*i.val+1 < 2*b+m
      omega
    · have hj := j.isLt
      change 2*b+j.val < 2*b+m
      omega⟩
  have inj : Function.Injective idx := by
    intro u v h
    exact position_injective (congrArg (fun t : Fin (2*b+m) => t.val) h)
  let other : Slot b m ≃ Fin (2*b+m) := Fintype.equivOfCardEq (by
    rw [dimension, Fintype.card_fin]
    omega)
  exact Equiv.ofBijective idx ⟨inj,(Finite.injective_iff_surjective_of_equiv
    (f:=idx) other).mp inj⟩

theorem cfChartOrder_position (u : Slot b m) :
    (cfChartOrder b m u).val = position u := rfl

private theorem cfDArg_same {K : Type} [Field K] (p q v w : K × K) :
    dArg (p-q) (v-w) = dArg (q-p) (w-v) := by
  have h (a y : K × K) : dArg (-a) (-y) = dArg a y := by
    rcases a with ⟨a₁,a₂⟩
    rcases y with ⟨y₁,y₂⟩
    simp [dArg, radius]
  simpa only [neg_sub] using h (q-p) (w-v)

/-- The paper's actual two unnormalised angular covectors, with the source
minus target in BOTH terms, on the same pinned affine section and tangent. -/
def cfAngleCoefficient {K : Type} [Field K] (x h : Chart K b m) (i : Fin (b+1))
    (t : Vertex b m) : K :=
  dArg (aerial x i - point x t) (speed h i - tangent h t) -
    dArg (bar (aerial x i) - point x t) (bar (speed h i) - tangent h t)

theorem cfAngleCoefficient_eq_form {K : Type} [Field K] (x h : Chart K b m)
    (i : Fin (b+1)) (t : Vertex b m) : cfAngleCoefficient x h i t = form x h i t := by
  unfold cfAngleCoefficient form
  rw [cfDArg_same (aerial x i) (point x t) (speed h i) (tangent h t),
    cfDArg_same (bar (aerial x i)) (point x t) (bar (speed h i)) (tangent h t)]

/-- CF is free to order the original edges by the native enumeration read
in increasing position; its positive coordinate list is NOT an arbitrary
edge indexing. Both lists are written here in the same explicit Fin order. -/
def cfFieldMatrix {K : Type} [Field K] (G : Graph b m) (x : Chart K b m) :
    Matrix (Fin (2*b+m)) (Fin (2*b+m)) K :=
  let ρ := (cfChartOrder b m).symm
  Matrix.of (fun i j => cfAngleCoefficient x (Pi.single (ρ j) 1) (G.src (ρ i)) (G.dst (ρ i)))

theorem original_cf_field_orientation {K : Type} [Field K] (G : Graph b m) (x : Chart K b m) :
    (cfFieldMatrix G x).det = (G.rows x).det := by
  let ρ := (cfChartOrder b m).symm
  have h : cfFieldMatrix G x = (G.rows x).submatrix ρ ρ := by
    ext i j
    exact cfAngleCoefficient_eq_form x (Pi.single (ρ j) 1) (G.src (ρ i)) (G.dst (ρ i))
  exact (congrArg Matrix.det h).trans (Matrix.det_submatrix_equiv_self ρ (G.rows x))

/-- This is the SAME genuine top/frame coefficient read in HHAngularCFRaw9.term9.
No permutation of the original arcs, or sign law of an arbitrary measure, is assumed. -/
theorem framed_cf_weight {K k : Type} [Field K] [LinearOrder K] [Field k]
    (v : Measure K k b m) (s : Top b m) :
    v.weight (frame s) =
      v.scalar (v.integrate (fun x => (cfFieldMatrix (frame s) x.val).det)) := by
  exact congrArg (fun f : OpenChart K b m → K => v.scalar (v.integrate f))
    (funext fun x => (original_cf_field_orientation (frame s) x.val).symm)

#print axioms cfChartOrder_position
#print axioms cfAngleCoefficient_eq_form
#print axioms original_cf_field_orientation
#print axioms framed_cf_weight
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeEdgeOrder31
end
