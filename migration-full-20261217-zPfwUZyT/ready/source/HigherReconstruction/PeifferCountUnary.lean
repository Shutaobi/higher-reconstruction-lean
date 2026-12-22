import HigherReconstruction.PeifferCountTaylor
import HigherReconstruction.PeifferCountFamily

/-! # The literal unary cohomology map and the inverse-matrix test -/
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
open BarTriangular BarVariation BarCoderivation
variable {J : ℤ → Type} {b : I → P k I} {e : Bool}
  {m : Ops k (Sigma J)} {F : Rows k I (Sigma J)}

def susp (J : ℤ → Type) (j : Sigma J) : ℤ := j.1-1

def entry (e : Bool) (F : Rows k I (Sigma J)) (n : ℤ) :
    Matrix (Coord I e n) (J n) k :=
  fun i j => rowValue e n (F [⟨n,j⟩]) i

theorem entry_change (ι : k →+* K) (n : ℤ) :
    entry e (changeRows ι F) n = shift ι (entry e F n) :=
  Matrix.ext fun i j => on_value ι e n (F [⟨n,j⟩]) i

namespace Taylor
variable (t : Taylor b e (susp J) m F) (hm : Minimal (susp J) m)
include t hm in
theorem cycle_exists (n : ℤ) (j : J n) :
    ∃ x : cycles (HExt.model b e).c n, into b e n x.val = F [⟨n,j⟩] := by
  have hg := t.grade [⟨n,j⟩]
  rw [show degree (susp J) [⟨n,j⟩] + 1 = n by simp [BarTriangular.degree,susp]] at hg
  obtain ⟨y,hy⟩ := into_onto b _ hg
  have closed : (HExt.model b e).c.d n y = 0 := by
    apply into_inj b e (n+1)
    rw [into_diff,hy,t.closed hm,map_zero]
  exact ⟨⟨y,closed⟩,hy⟩

def image (n : ℤ) (j : J n) : H (HExt.model b e).c n :=
  cls (HExt.model b e).c n (t.cycle_exists hm n j).choose

theorem image_coord (h : ∀ i, constantCoeff (b i) = 0) (n : ℤ) (j : J n) (i : Coord I e n) :
    coords h e n (t.image hm n j) i = entry e F n i j := by
  rw [image,coords_cls,(t.cycle_exists hm n j).choose_spec]
  rfl

variable [∀ n, Fintype (J n)]
/-- Source m₁=0, so every source class is a finite linear combination of the
degree n basis vectors; these go to the actual classes of the unary outputs. -/
def onClasses (n : ℤ) : (J n → k) →ₗ[k] H (HExt.model b e).c n :=
  family (t.image hm n)

theorem bijective_iff (h : ∀ i, constantCoeff (b i) = 0) (n : ℤ) :
    Function.Bijective (t.onClasses hm n) ↔ ∃ N, Inverse (entry e F n) N := by
  rw [onClasses,family_iff (t.image hm n) (coords h e n)]
  have hM : (fun i j => coords h e n (t.image hm n j) i : Matrix _ _ k) = entry e F n :=
    Matrix.ext fun i j => t.image_coord hm h n j i
  rw [hM]
end Taylor

variable [∀ n, Fintype (J n)]
abbrev Witness (k I : Type*) [Field k] [Fintype I] (e : Bool) (J : ℤ → Type) :=
  ∀ n : ℤ, Matrix (J n) (Coord I e n) k

/-- The inverse is intentionally part of the data to be transported. -/
def Good (e : Bool) (F : Rows k I (Sigma J)) (N : Witness k I e J) : Prop :=
  ∀ n, Inverse (entry e F n) (N n)

def changeWitness (ι : k →+* K) (N : Witness k I e J) : Witness K I e J :=
  fun n => shift ι (N n)

theorem good_iff (ι : k →+* K) (N : Witness k I e J) :
    Good e (changeRows ι F) (changeWitness ι N) ↔ Good e F N := by
  apply forall_congr'
  intro n
  rw [entry_change,changeWitness,shift_iff]

theorem Taylor.quasi_iff (t : Taylor b e (susp J) m F) (hm : Minimal (susp J) m)
    (h : ∀ i, constantCoeff (b i) = 0) :
    (∀ n, Function.Bijective (t.onClasses hm n)) ↔ ∃ N, Good e F N := by
  constructor
  · intro q
    exact Classical.axiomOfChoice (fun n => (t.bijective_iff hm h n).mp (q n))
  · rintro ⟨N,i⟩ n
    exact (t.bijective_iff hm h n).mpr ⟨N n,i n⟩

theorem Cover.inverses (N : Witness k I e J) :
    Cover (fun L : Subfield k => ∃ N₀, changeWitness L.subtype N₀ = N) := by
  refine Cover.imp (Cover.all (P := fun n (L : Subfield k) =>
    ∃ y, shift L.subtype y = N n) (fun n => Cover.matrix_entries (N n))) ?_
  intro L h
  choose f hf using h
  exact ⟨f,funext hf⟩

#print axioms Taylor.quasi_iff
#print axioms good_iff
#print axioms Cover.inverses

end HigherReconstruction.ContactDescent.Small

