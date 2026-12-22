import HigherReconstruction.PeifferCountCoordinates
/-! # Coordinates and raw equations for the two actual HExt dg algebras -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open scoped Classical
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] {I : Type w} [Fintype I]
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3600

variable (b : I → P k I)

def ordinaryFlat (n : ℤ) : (ordinaryK b).X n →ₗ[k] Square.Flat k I where
  toFun x := (x.val,0)
  map_add' _ _ := Prod.ext rfl (zero_add _).symm
  map_smul' a _ := Prod.ext rfl (smul_zero a).symm

def into : ∀ (e : Bool) (n : ℤ), (HExt.model b e).c.X n →ₗ[k] Square.Flat k I
  | false,n => ordinaryFlat b n
  | true,n => Square.coeff b n

theorem into_inj (e : Bool) (n : ℤ) : Function.Injective (into b e n) := by
  cases e
  · exact fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  · exact Square.coeff_injective b n

theorem into_diff {e : Bool} {n : ℤ} (x : (HExt.model b e).c.X n) :
    into b e (n+1) ((HExt.model b e).c.d n x) = Square.diff b (into b e n x) := by
  cases e
  · exact Prod.ext rfl (map_zero (delta (D b))).symm
  · rfl

theorem into_mul {e : Bool} {p q n : ℤ} (h : p+q=n)
    (x : (HExt.model b e).c.X p) (y : (HExt.model b e).c.X q) :
    into b e n ((HExt.model b e).m h x y) =
      Square.product (into b e p x) (into b e q y) := by
  cases e
  · change (x.val*y.val,(0 : ordinary k I)) = Square.product (x.val,0) (y.val,0)
    simp [Square.product]
  · rfl

theorem into_unit (e : Bool) : into b e 0 (HExt.model b e).u = (1,0) := by cases e <;> rfl

def Homogeneous (e : Bool) (n : ℤ) (x : Square.Flat k I) : Prop :=
  wt n x.1 ∧ wt (n-1) x.2 ∧ (e = false → x.2 = 0)

theorem into_grade (e : Bool) (n : ℤ) (x : (HExt.model b e).c.X n) :
    Homogeneous e n (into b e n x) := by
  cases e
  · exact ⟨x.property,Submodule.zero_mem (rows k I (n-1)),fun _ => rfl⟩
  · exact ⟨x.1.property,x.2.property,by simp⟩

theorem into_onto {e : Bool} {n : ℤ} (x : Square.Flat k I) (h : Homogeneous e n x) :
    ∃ y, into b e n y = x := by
  cases e
  · exact ⟨⟨x.1,h.1⟩,Prod.ext rfl (h.2.2 rfl).symm⟩
  · exact ⟨(⟨x.1,h.1⟩,⟨x.2,h.2.1⟩),rfl⟩

def stitch (U V : Type) : ((U → k) × (V → k)) ≃ₗ[k] ((U ⊕ V) → k) where
  toFun x := Sum.elim x.1 x.2
  invFun y := (y ∘ Sum.inl,y ∘ Sum.inr)
  left_inv _ := rfl
  right_inv _ := by funext i; cases i <;> rfl
  map_add' _ _ := by funext i; cases i <;> rfl
  map_smul' _ _ := by funext i; cases i <;> rfl

variable {b}
def coords (h : ∀ i, constantCoeff (b i) = 0) :
    ∀ (e : Bool) (n : ℤ), H (HExt.model b e).c n ≃ₗ[k] (Coord I e n → k)
  | false,n => ordinaryCoords h n
  | true,n => (HExt.Rows.equiv b n).trans
      (((ordinaryCoords h n).prodCongr (ordinaryCoords h (n-1))).trans (stitch _ _))

def rowValue : ∀ (e : Bool) (n : ℤ), Square.Flat k I → Coord I e n → k
  | false,_,x => fun i => Side.sample Side.first x.1 i.i i.q
  | true,_,x => Sum.elim (fun i => Side.sample Side.first x.1 i.i i.q)
      (fun i => Side.sample Side.first x.2 i.i i.q)

theorem coords_cls (h : ∀ i, constantCoeff (b i) = 0) (e : Bool) (n : ℤ)
    (x : cycles (HExt.model b e).c n) :
    coords h e n (cls (HExt.model b e).c n x) = rowValue e n (into b e n x.val) := by
  cases e <;> rfl

#print axioms into_mul
#print axioms into_onto
#print axioms coords_cls

end HigherReconstruction.ContactDescent.Small

