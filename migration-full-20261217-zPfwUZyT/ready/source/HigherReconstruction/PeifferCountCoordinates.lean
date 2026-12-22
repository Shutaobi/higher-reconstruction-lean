import HigherReconstruction.PeifferCountMatrix

/-! # The actual unary target space uses the corrected contraction coordinates.
No base change of a completed module or of a cohomology group is invoked. -/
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

open DiagonalEnriched
namespace Frame
variable {D : Cochain.{u,w} k} {J : ℤ → Type}
variable (T : DiagonalTensor.Data D J) (e : DiagonalTensor.ListOf D J)
variable (ok : Matches T e (Chain.id D))

def read (n : ℤ) : cycles D n →ₗ[k] (J n → k) :=
  LinearMap.pi fun i => (T.ev n i).comp (cycles D n).subtype

def readH (n : ℤ) : H D n →ₗ[k] (J n → k) :=
  (exacts D n).liftQ (read T n) (by
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
    intro x hx
    obtain ⟨w,hw⟩ := (boundary_at _).mp (show x.val ∈ boundaries D (m+1) from hx)
    apply LinearMap.mem_ker.mpr
    funext i
    change T.ev (m+1) i x.val = 0
    rw [← hw]
    exact T.annihilate m w i)

theorem readH_cls (n : ℤ) (x : cycles D n) (i : J n) :
    readH T n (cls D n x) i = T.ev n i x.val := rfl

theorem readH_inj (n : ℤ) : Function.Injective (readH T n) := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  intro x y h
  obtain ⟨x,rfl⟩ := (exacts D (m+1)).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts D (m+1)).mkQ_surjective y
  apply (cls_eq x y).mpr
  apply (boundary_at _).mpr
  apply T.exactAt
  · exact (x-y).property
  · intro i
    rw [map_sub,sub_eq_zero]
    exact congrFun h i

include ok in
theorem readH_bij (n : ℤ) [Fintype (J n)] : Function.Bijective (readH T n) := by
  refine ⟨readH_inj T n,?_⟩
  intro a
  let t := ∑ i : J n, a i • e.term n i
  have h : D.d n t = 0 := by simp [t,e.closed]
  refine ⟨cls D n ⟨t,h⟩,?_⟩
  funext i
  rw [readH_cls]
  exact (eval_sum T e (Chain.id D) ok n Finset.univ a i).trans (if_pos (Finset.mem_univ i))

#print axioms readH_bij
end Frame

abbrev Address (I : Type*) [Fintype I] := Side.Address I Side.first
def Coord (I : Type*) [Fintype I] : Bool → ℤ → Type
  | false, n => Address I n
  | true, n => Address I n ⊕ Address I (n-1)

instance coordFinite (e : Bool) (n : ℤ) : Finite (Coord I e n) := by
  cases e <;> unfold Coord <;> infer_instance
instance coordFintype (e : Bool) (n : ℤ) : Fintype (Coord I e n) :=
  Fintype.ofFinite _

abbrev Index (I : Type*) [Fintype I] (e : Bool) := Σ n, Coord I e n
example (e : Bool) : Countable (Index I e) := by infer_instance

variable {b : I → P k I}
def ordinaryCoords (h : ∀ i, constantCoeff (b i) = 0) (n : ℤ) :
    H (ordinaryK b) n ≃ₗ[k] (Address I n → k) := by
  letI := Fintype.ofFinite (Address I n)
  exact LinearEquiv.ofBijective _
    (Frame.readH_bij _ _ (Side.frame_match h Side.first) n)

theorem ordinaryCoords_cls (h : ∀ i, constantCoeff (b i) = 0) (n : ℤ)
    (x : cycles (ordinaryK b) n) (i : Address I n) :
    ordinaryCoords h n (cls (ordinaryK b) n x) i = Side.record b i x.val := rfl

#print axioms ordinaryCoords

end HigherReconstruction.ContactDescent.Small

