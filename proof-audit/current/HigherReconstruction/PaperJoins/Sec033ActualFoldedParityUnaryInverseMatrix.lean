import HigherReconstruction.PaperJoins.Sec033ActualFoldedParityTaylorMinimalCoefficientTransport
import HigherReconstruction.PeifferCountUnary

/-! Exact finite matrices for the two actual parity cohomologies.
The transported inverse matrices witness genuine quasi-isomorphisms
on the actual ordinary/Clifford folded point algebra; merely having
invertible rows of unrelated finite spaces is not assumed sufficient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] {I : Type w} [Fintype I]
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

omit [Fintype I] in
private theorem foldedFlatProduct_zero_left33 (a c : Bool) (x : Square.Flat k I) :
    foldedFlatProduct33 a c 0 x=0 := by
  cases a <;> cases c <;> simp [foldedFlatProduct33,Square.product,periodScalePair33]

omit [Fintype I] in
private theorem foldedFlatProduct_zero_right33 (a c : Bool) (x : Square.Flat k I) :
    foldedFlatProduct33 a c x 0=0 := by
  cases a <;> cases c <;> simp [foldedFlatProduct33,Square.product,periodScalePair33]

omit [Fintype I] in
private theorem periodScalePair_plus_inverse33 (x : Square.Flat k I) :
    periodScalePair33 1 (periodScalePair33 (-1) x)=x := by
  have h : uPow k I 1*uPow k I (-1)=1 := u_cancel k I
  exact Prod.ext (by change _ • (_ • x.1)=x.1;rw [smul_smul,h,one_smul])
    (by change _ • (_ • x.2)=x.2;rw [smul_smul,h,one_smul])

private theorem foldedFlatDiff_zero_implies_raw33 (b : I→P k I) (a : Bool)
    (x : Square.Flat k I) (h : foldedFlatDiff33 b a x=0) : Square.diff b x=0 := by
  cases a
  · exact h
  · have h' := congrArg (periodScalePair33 1) h
    change periodScalePair33 1 (periodScalePair33 (-1) (Square.diff b x))=
      periodScalePair33 1 (0:Square.Flat k I) at h'
    rw [periodScalePair_plus_inverse33] at h'
    exact h'.trans (by simp [periodScalePair33])

section Closed
variable {A : Type*} {b : I→P k I} {e : Bool} {g : A→ℤ} {u : A}
  {m : Ops k A} {F : Rows k I A}

theorem FoldedTaylorRows33.closed33 (t : FoldedTaylorRows33 b e g u m F)
    (hm : FoldedMinimalRows33 g u m) (a : A) : Square.diff b (F [a])=0 := by
  apply foldedFlatDiff_zero_implies_raw33 b (foldedRowParity33 g [a])
  have h := t.chain [a]
  have s : insertionSites [a] = [([],[a],[])] := rfl
  have p : splits [a] = [([],[a]),([a],[])] := rfl
  simp only [insertionBar_word,s,insertAt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    hm.unary,map_zero,mul_zero,zero_mul,smul_zero,foldedQuadratic33,p,t.empty,
    foldedFlatProduct_zero_left33,foldedFlatProduct_zero_right33,add_zero] at h
  exact h.symm
end Closed

def foldedSusp33 (J : Bool→Type) (j : Sigma J) : ℤ := foldDegree33 j.1-1

omit [Fintype I] in
theorem foldedSingletonDegree33 (J : Bool→Type) (a : Bool) (j : J a) :
    foldedRowDegree33 (foldedSusp33 J) [⟨a,j⟩]=foldDegree33 a := by
  cases a <;> rfl

variable {J : Bool→Type} {unit : Sigma J} {b : I→P k I} {e : Bool}
  {m : Ops k (Sigma J)} {F : Rows k I (Sigma J)}

def foldedEntry33 (e : Bool) (F : Rows k I (Sigma J)) (a : Bool) :
    Matrix (Coord I e (foldDegree33 a)) (J a) k :=
  fun i j => rowValue e (foldDegree33 a) (F [⟨a,j⟩]) i

theorem foldedEntry_change33 (ι : k→+* K) (a : Bool) :
    foldedEntry33 e (changeRows ι F) a = shift ι (foldedEntry33 e F a) :=
  Matrix.ext fun i j => on_value ι e (foldDegree33 a) (F [⟨a,j⟩]) i

namespace FoldedTaylorRows33
variable (t : FoldedTaylorRows33 b e (foldedSusp33 J) unit m F)
  (hm : FoldedMinimalRows33 (foldedSusp33 J) unit m)
include t hm in
theorem cycle_exists33 (a : Bool) (j : J a) :
    ∃ x : cycles (HExt.model b e).c (foldDegree33 a),
      into b e (foldDegree33 a) x.val = F [⟨a,j⟩] := by
  have hg := t.grade [⟨a,j⟩]
  rw [foldedSingletonDegree33] at hg
  obtain ⟨y,hy⟩ := into_onto b _ hg
  have hc : (HExt.model b e).c.d (foldDegree33 a) y=0 := by
    apply into_inj b e (foldDegree33 a+1)
    rw [into_diff,hy,t.closed33 hm,map_zero]
  exact ⟨⟨y,hc⟩,hy⟩

def image33 (a : Bool) (j : J a) : H (HExt.model b e).c (foldDegree33 a) :=
  cls (HExt.model b e).c (foldDegree33 a) (t.cycle_exists33 hm a j).choose

theorem image_coord33 (h : ∀ i,constantCoeff (b i)=0) (a : Bool) (j : J a)
    (i : Coord I e (foldDegree33 a)) :
    coords h e (foldDegree33 a) (t.image33 hm a j) i=foldedEntry33 e F a i j := by
  rw [image33,coords_cls,(t.cycle_exists33 hm a j).choose_spec]
  rfl

variable [∀ a,Fintype (J a)]
def onClasses33 (a : Bool) : (J a→k) →ₗ[k] H (HExt.model b e).c (foldDegree33 a) :=
  family (t.image33 hm a)

theorem bijective_iff33 (h : ∀ i,constantCoeff (b i)=0) (a : Bool) :
    Function.Bijective (t.onClasses33 hm a) ↔
      ∃ N,Inverse (foldedEntry33 e F a) N := by
  rw [onClasses33,family_iff (t.image33 hm a) (coords h e (foldDegree33 a))]
  have hM : (fun i j => coords h e (foldDegree33 a) (t.image33 hm a j) i : Matrix _ _ k)=
      foldedEntry33 e F a := Matrix.ext fun i j=> t.image_coord33 hm h a j i
  rw [hM]
end FoldedTaylorRows33

variable [∀ a,Fintype (J a)]
abbrev FoldedWitness33 (k I : Type*) [Field k] [Fintype I] (e : Bool) (J : Bool→Type) :=
  ∀ a : Bool,Matrix (J a) (Coord I e (foldDegree33 a)) k

def FoldedGood33 (e : Bool) (F : Rows k I (Sigma J)) (N : FoldedWitness33 k I e J) : Prop :=
  ∀ a,Inverse (foldedEntry33 e F a) (N a)

def changeFoldedWitness33 (ι : k→+* K) (N : FoldedWitness33 k I e J) : FoldedWitness33 K I e J :=
  fun a=>shift ι (N a)

theorem foldedGood_iff33 (ι : k→+* K) (N : FoldedWitness33 k I e J) :
    FoldedGood33 e (changeRows ι F) (changeFoldedWitness33 ι N) ↔ FoldedGood33 e F N := by
  apply forall_congr'
  intro a
  rw [foldedEntry_change33,changeFoldedWitness33,shift_iff]

theorem FoldedTaylorRows33.quasi_iff33
    (t : FoldedTaylorRows33 b e (foldedSusp33 J) unit m F)
    (hm : FoldedMinimalRows33 (foldedSusp33 J) unit m)
    (h : ∀ i,constantCoeff (b i)=0) :
    (∀ a,Function.Bijective (t.onClasses33 hm a)) ↔ ∃ N,FoldedGood33 e F N := by
  constructor
  · intro q
    exact Classical.axiomOfChoice (fun a=>(t.bijective_iff33 hm h a).mp (q a))
  · rintro ⟨N,i⟩ a
    exact (t.bijective_iff33 hm h a).mpr ⟨N a,i a⟩

theorem Cover.foldedInverses33 (N : FoldedWitness33 k I e J) :
    Cover (fun L : Subfield k => ∃ N₀,changeFoldedWitness33 L.subtype N₀=N) := by
  refine Cover.imp (Cover.all (P:=fun a (L : Subfield k)=>
    ∃ y,shift L.subtype y=N a) (fun a=>Cover.matrix_entries (N a))) ?_
  intro L h
  choose f hf using h
  exact ⟨f,funext hf⟩

#print axioms FoldedTaylorRows33.closed33
#print axioms FoldedTaylorRows33.cycle_exists33
#print axioms FoldedTaylorRows33.bijective_iff33
#print axioms FoldedTaylorRows33.quasi_iff33
#print axioms foldedGood_iff33
#print axioms Cover.foldedInverses33
end HigherReconstruction.ContactDescent.Small
