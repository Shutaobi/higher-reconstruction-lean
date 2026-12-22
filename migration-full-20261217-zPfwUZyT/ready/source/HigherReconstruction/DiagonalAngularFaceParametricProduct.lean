import HigherReconstruction.DiagonalAngularFaceParametric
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

namespace ParametricFace
open FaceCensus
open Motion.Stokes.Configuration

/-- Actual factor graph types. With no aerials, the only dimension-
matched factor is two ordered grounds and its weight is the unit.
This does not invent a zero-aerial Graph type. -/
inductive Factor : ℕ → ℕ → Type
  | ground : Factor 0 2
  | graph : Graph b m → Factor (b+1) m

namespace Factor
variable {a : ℕ}

def Axis : Factor a m → Type
  | .ground => Fin 0
  | .graph (b:=b) _ => Slot b m
instance (B : Factor a m) : Fintype B.Axis := by cases B <;> dsimp [Axis] <;> infer_instance
instance (B : Factor a m) : DecidableEq B.Axis := by cases B <;> dsimp [Axis] <;> infer_instance

theorem axis_card (B : Factor a m) : Fintype.card B.Axis = 2*a+m-2 := by
  cases B
  · rfl
  · exact Angle.dimension _ _

def edge (B : Factor a m) (i : B.Axis) : Fin a × (Fin a ⊕ Fin m) :=
  match B with
  | .ground => Fin.elim0 i
  | .graph G => (G.src i,G.dst i)

variable [LinearOrder K]

def X : Factor a m → Type z
  | .ground => PUnit
  | .graph (b:=b) _ => OpenChart K b m

def rows (B : Factor a m) (x : B.X (K:=K)) : Matrix B.Axis B.Axis K :=
  match B with
  | .ground => Matrix.of fun i _ => Fin.elim0 i
  | .graph G => G.rows x.val

def integral (A : Analytic K k) (B : Factor a m) (f : B.X (K:=K) → K) : K :=
  match B with
  | .ground => f ⟨⟩
  | .graph (b:=b) _ => A.chart b m f

def density (B : Factor a m) (x : B.X (K:=K)) : K := (B.rows x).det

def weight (A : Analytic K k) (B : Factor a m) : k :=
  A.scalar (B.integral A B.density / A.τ ^ Fintype.card B.Axis)

omit [CharZero k] in
theorem weight_ground (A : Analytic K k) : weight A .ground = 1 := by
  letI : IsEmpty Factor.ground.Axis := ⟨fun i => Fin.elim0 i⟩
  have e : ((Factor.ground).rows (K:=K) PUnit.unit).det = 1 := Matrix.det_isEmpty
  simp [weight,integral,density,e]

omit [CharZero k] in
theorem weight_graph (A : Analytic K k) (G : Graph b m) :
    weight A (.graph G) = (A.volumes b m).weight G := rfl

end Factor

namespace RealFace.Local
variable [LinearOrder K] {G : Codim b m} {F : RealFace G} (V : F.Local (K:=K))

/-- Actual per-face chart restriction, only when the geometry identifies
these specific inner and outer graphs, selected arc order and factor
coordinates. The outer graph is not an arbitrary replacement weight. -/
structure Product (A : Analytic K k)
    (S : Factor F.aerials.card F.grounds.card)
    (T : Factor (b+1-F.aerials.card) (m-F.grounds.card+1)) where
  axes : S.Axis ⊕ T.Axis ≃ G.arcs
  permutation : Equiv.Perm (S.Axis ⊕ T.Axis)
  chart : S.X (K:=K) × T.X (K:=K) → V.X
  integrate : (S.X (K:=K) × T.X (K:=K) → K) → K
  pullback : V.integrate (fun x => (V.rows x).det) =
    integrate ((fun x => (V.rows x).det) ∘ chart)
  negative : integrate (-(fun p => S.density p.1 * T.density p.2)) =
    -integrate (fun p => S.density p.1 * T.density p.2)
  restriction : ∀ x y, (V.rows (chart (x,y))).submatrix axes axes =
    (Matrix.fromBlocks (S.rows x) 0 0 (T.rows y)).submatrix permutation id
  fubini : integrate (fun p => S.density p.1 * T.density p.2) =
    S.integral A S.density * T.integral A T.density

variable {V} {A : Analytic K k} {S : Factor F.aerials.card F.grounds.card}
  {T : Factor (b+1-F.aerials.card) (m-F.grounds.card+1)}

omit [CharZero k] in
theorem Product.read (H : V.Product A S T) (p : S.X (K:=K) × T.X (K:=K)) :
    (V.rows (H.chart p)).det =
      (Equiv.Perm.sign H.permutation : ℤ) * (S.density p.1 * T.density p.2) := by
  have e := congrArg Matrix.det (H.restriction p.1 p.2)
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_permute,Matrix.det_fromBlocks_zero₁₂] at e
  exact e

omit [CharZero k] in
theorem Product.factor (H : V.Product A S T) :
    V.value A =
      A.scalar (koszulSign K F.exponent * (Equiv.Perm.sign H.permutation : ℤ)) *
        S.weight A * T.weight A := by
  have e : (fun x => (V.rows x).det) ∘ H.chart =
      (fun p : S.X (K:=K) × T.X (K:=K) => ((Equiv.Perm.sign H.permutation : ℤ):K) * (S.density p.1 * T.density p.2)) :=
    funext H.read
  have d := Fintype.card_congr H.axes
  rw [Fintype.card_sum,Fintype.card_coe] at d
  rw [value,H.pullback,e,← d,pow_add]
  have f : H.integrate (fun p => (Equiv.Perm.sign H.permutation : ℤ) *
        (S.density p.1 * T.density p.2)) =
      (Equiv.Perm.sign H.permutation : ℤ) * (S.integral A S.density * T.integral A T.density) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign H.permutation) with h|h
    · simpa [h] using H.fubini
    · simp only [h,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul]
      rw [show (fun p : S.X (K:=K) × T.X (K:=K) => -(S.density p.1 * T.density p.2)) =
        -(fun p : S.X (K:=K) × T.X (K:=K) => S.density p.1 * T.density p.2) from rfl,H.negative,H.fubini]
  rw [f,Factor.weight,Factor.weight,← map_mul,← map_mul]
  congr 1
  simp only [div_eq_mul_inv,mul_inv]
  ac_rfl

#print axioms Factor.axis_card
#print axioms Factor.weight_ground
#print axioms Factor.weight_graph
#print axioms Product.read
#print axioms Product.factor
end RealFace.Local
end ParametricFace

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

