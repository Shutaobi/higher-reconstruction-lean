import HigherReconstruction.PaperJoins.Sec085ActualHcHcPairWithPublishedArithmetic
import HigherReconstruction.FWFinite
import Mathlib.Algebra.Polynomial.Module.Basic

/-! The actual zero-moment ordinary presentation has the homogeneous
arrow-length coaction. Vertex degree zero, arrow degree one; the
ordinary presentation (not the Hilbert formula) constructs it. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length
open HigherReconstruction.D5Contact.Formal.Geometry.Moment
open Edge
universe u
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
variable (D : Diagram (0 : Weyl.Vec K) B)

private theorem monomialZero85 (x : B) :
    _root_.Polynomial.monomial 0 x = _root_.Polynomial.C x :=
  _root_.Polynomial.monomial_zero_left x

def zeroMomentScaleDiagram85 : Diagram (0 : Weyl.Vec K) (_root_.Polynomial B) where
  E i := _root_.Polynomial.C (D.E i)
  X a := _root_.Polynomial.monomial 1 (D.X a)
  ortho i j := by
    by_cases h : i=j
    · simp [← map_mul,D.ortho,h]
    · simp [← map_mul,D.ortho,h]
  source a := by
    rw [← monomialZero85, _root_.Polynomial.monomial_mul_monomial,zero_add,D.source]
  target a := by
    rw [← monomialZero85, _root_.Polynomial.monomial_mul_monomial,add_zero,D.target]
  first := by
    have h : D.X u₁ * D.X v₁ = 0 := by simpa using D.first
    simp [_root_.Polynomial.monomial_mul_monomial,h]
  second := by
    have h : D.X u₂ * D.X v₂ - D.X v₁ * D.X u₁ = 0 := by simpa using D.second
    simp [_root_.Polynomial.monomial_mul_monomial, ← map_sub,h]
  fork := by
    have h : D.X Edge.plus * D.X qplus + D.X Edge.minus * D.X qminus -
      D.X v₂ * D.X u₂ = 0 := by simpa using D.fork
    simp [_root_.Polynomial.monomial_mul_monomial, ← map_add, ← map_sub,h]
  pos := by
    have h : D.X qplus * D.X Edge.plus = 0 := by simpa using D.pos
    simp [_root_.Polynomial.monomial_mul_monomial,h]
  neg := by
    have h : D.X qminus * D.X Edge.minus = 0 := by simpa using D.neg
    simp [_root_.Polynomial.monomial_mul_monomial,h]

theorem zeroMomentScaleFull85 (p : Presented D) : Full (zeroMomentScaleDiagram85 D) := by
  change _root_.Polynomial.C (D.E 0) + _root_.Polynomial.C (D.E 1) + _root_.Polynomial.C (D.E 2) +
    _root_.Polynomial.C (D.E 3) + _root_.Polynomial.C (D.E 4) = 1
  have h : D.E 0 + D.E 1 + D.E 2 + D.E 3 + D.E 4 = 1 := p.one
  simpa only [map_add,map_one] using congrArg (_root_.Polynomial.C : B →+* _root_.Polynomial B) h

variable {D} (p : Presented D)

def zeroMomentScale85 : B →ₐ[K] _root_.Polynomial B :=
  p.lift (zeroMomentScaleDiagram85 D) (zeroMomentScaleFull85 D p)

theorem zeroMomentScaleVertex85 (i : V) :
    zeroMomentScale85 p (D.E i) = _root_.Polynomial.C (D.E i) :=
  p.lift_e _ _ i

theorem zeroMomentScaleArrow85 (a : Edge) :
    zeroMomentScale85 p (D.X a) = _root_.Polynomial.monomial 1 (D.X a) :=
  p.lift_a _ _ a

theorem zeroMomentScalePath85 (i : V) (w : List Edge) :
    zeroMomentScale85 p (path D i w) = _root_.Polynomial.monomial w.length (path D i w) := by
  induction w with
  | nil =>
    simpa only [path_nil,zeroMomentScaleVertex85] using
      (monomialZero85 (D.E i)).symm
  | cons a w ih =>
    simp only [path_cons,map_mul,zeroMomentScaleArrow85,ih,_root_.Polynomial.monomial_mul_monomial,
      List.length_cons,Nat.add_comm]

def zeroMomentCoefficient85 (n : ℕ) : B →ₗ[K] B where
  toFun x := (zeroMomentScale85 p x).coeff n
  map_add' x y := by rw [map_add,_root_.Polynomial.coeff_add]
  map_smul' r x := by simp only [map_smul,_root_.Polynomial.coeff_smul, RingHom.id_apply]

theorem zeroMomentCoefficientPath85 (n : ℕ) (i : V) (w : List Edge) :
    zeroMomentCoefficient85 p n (path D i w) =
      if w.length = n then path D i w else 0 := by
  change (zeroMomentScale85 p (path D i w)).coeff n = _
  by_cases h : w.length = n
  · simp [zeroMomentScalePath85,h]
  · simp [zeroMomentScalePath85,_root_.Polynomial.coeff_monomial,h]

theorem zeroMomentCoefficientVertexLeft85 (n : ℕ) (i : V) (x : B) :
    zeroMomentCoefficient85 p n (D.E i * x) = D.E i * zeroMomentCoefficient85 p n x := by
  change (zeroMomentScale85 p (D.E i * x)).coeff n =
    D.E i * (zeroMomentScale85 p x).coeff n
  rw [map_mul,zeroMomentScaleVertex85,_root_.Polynomial.coeff_C_mul]

theorem zeroMomentCoefficientVertexRight85 (n : ℕ) (i : V) (x : B) :
    zeroMomentCoefficient85 p n (x * D.E i) = zeroMomentCoefficient85 p n x * D.E i := by
  change (zeroMomentScale85 p (x * D.E i)).coeff n =
    (zeroMomentScale85 p x).coeff n * D.E i
  rw [map_mul,zeroMomentScaleVertex85,_root_.Polynomial.coeff_mul_C]

#print axioms zeroMomentScalePath85
#print axioms zeroMomentCoefficientPath85
#print axioms zeroMomentCoefficientVertexLeft85
#print axioms zeroMomentCoefficientVertexRight85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length
end
