import HigherReconstruction.PaperJoins.Sec081ActualComputedKarProjectionSameWireTarget
import HigherReconstruction.D5GeoCartan

/-! The actual computed marked lift is changed by one genuine native
Weyl element to a scalar times the identity or the single last-axis
sign. On the literal quotient this Weyl change preserves the product
of roots and the square polynomial, hence every quotient coefficient.
It is a choice of lift and diagram-labeling, not an assertion about
isomorphism of independently chosen resolution chambers. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry
open KMActualCartan81
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000

namespace KMActualCartan81

private theorem actualD5IntegerSignProduct81 (e : Fin 5 → ℤ)
    (he : ∀ i,e i=1∨e i= -1) :
    (∏ i,e i)=1∨(∏ i,e i)= -1 := by
  rw [Fin.prod_univ_five]
  rcases he 0 with h0|h0 <;> rcases he 1 with h1|h1 <;>
    rcases he 2 with h2|h2 <;> rcases he 3 with h3|h3 <;> rcases he 4 with h4|h4 <;>
    norm_num [h0,h1,h2,h3,h4]

def actualD5RemainingDiagramSign81 (e : Fin 5 → ℤ) (i : Fin 5) : ℤ :=
  if i=(4:Fin 5) then ∏ j,e j else 1

private theorem actualD5RemainingDiagramSignProduct81 (e : Fin 5 → ℤ) :
    (∏ i,actualD5RemainingDiagramSign81 e i) = ∏ i,e i := by
  classical
  rw [Finset.prod_eq_single (4:Fin 5)]
  · simp [actualD5RemainingDiagramSign81]
  · intro i _ hi
    simp [actualD5RemainingDiagramSign81,hi]
  · simp

private theorem actualD5RemainingDiagramSignIsSign81 (e : Fin 5 → ℤ)
    (he : ∀ i,e i=1∨e i= -1) (i : Fin 5) :
    actualD5RemainingDiagramSign81 e i=1∨actualD5RemainingDiagramSign81 e i= -1 := by
  by_cases hi : i=(4:Fin 5)
  · simpa [actualD5RemainingDiagramSign81,hi] using actualD5IntegerSignProduct81 e he
  · simp [actualD5RemainingDiagramSign81,hi]

private theorem actualD5IntSignSquare81 (e : ℤ) (h : e=1∨e= -1) :
    (e:ℂ)^2=1 := by rcases h with he|he <;> norm_num [he]

/-- An actual diagonal signed linear automorphism, self-inverse. -/
def actualD5NativeSignGL81 (e : Fin 5 → ℤ) (he : ∀ i,e i=1∨e i= -1) : Weyl.GL ℂ where
  toFun v i := (e i:ℂ)*v i
  invFun v i := (e i:ℂ)*v i
  left_inv v := by
    funext i
    change (e i:ℂ)*((e i:ℂ)*v i)=_
    rw [←mul_assoc,←pow_two,actualD5IntSignSquare81 (e i) (he i),one_mul]
  right_inv v := by
    funext i
    change (e i:ℂ)*((e i:ℂ)*v i)=_
    rw [←mul_assoc,←pow_two,actualD5IntSignSquare81 (e i) (he i),one_mul]
  map_add' a b := by ext i; exact mul_add _ _ _
  map_smul' a v := by ext i; exact mul_left_comm _ _ _

/-- A row signed permutation in the existing native GL coordinates. -/
def actualD5NativeRowSignedGL81 (p : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ)
    (he : ∀ i,e i=1∨e i= -1) : Weyl.GL ℂ :=
  (Weyl.perm p.symm).trans (actualD5NativeSignGL81 e he)

theorem actualD5NativeRowSignedGLApply81 (p : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ)
    (he : ∀ i,e i=1∨e i= -1) (v : Weyl.Vec ℂ) (i : Fin 5) :
    actualD5NativeRowSignedGL81 p e he v i = (e i:ℂ)*v (p i) := by
  change (e i:ℂ)*v (p.symm.symm i)=_
  rw [Equiv.symm_symm]

/-- The sign parity is the genuine native WeylMap condition, not a
different matrix representation. -/
theorem actualD5NativeRowSignedGLIsWeyl81
    (p : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ) (he : ∀ i,e i=1∨e i= -1)
    (even : (∏ i,e i)=1) : Weyl.WeylMap (actualD5NativeRowSignedGL81 p e he) := by
  refine ⟨p.symm,fun j=>(e (p.symm j):ℂ),fun j=>actualD5IntSignSquare81 _ (he _),?_,?_⟩
  · rw [Fintype.prod_equiv p.symm (fun j=>(e (p.symm j):ℂ)) (fun j=>(e j:ℂ)) (fun _=>rfl)]
    change (∏ j,(Int.castRingHom ℂ) (e j))=1
    rw [←map_prod,even,map_one]
  · intro j
    funext i
    rw [actualD5NativeRowSignedGLApply81]
    change (e i:ℂ)*(if p i=j then 1 else 0)=
      (e (p.symm j):ℂ)*(if i=p.symm j then 1 else 0)
    by_cases hi : i=p.symm j
    · simp [hi,p.apply_symm_apply]
    · have hj : p i≠j := fun g=>hi (by simpa using congrArg p.symm g)
      simp [hi,hj]

/-- The literal invariant quotient read in the native GL model. -/
theorem actualD5NativeWeylPreservesLiteralQuotient81
    (w : Weyl.GL ℂ) (hw : Weyl.WeylMap w) (b : Weyl.Vec ℂ) :
    Weyl.orbitProduct (w b)=Weyl.orbitProduct b ∧ Weyl.familyF (w b)=Weyl.familyF b := by
  refine ⟨hw.product b,?_⟩
  obtain ⟨p,ε,hε,_hprod,hb⟩ := hw
  have hread (i : Fin 5) : w b (p i)=(1:ℂ)*ε i*b i := by
    simpa using Weyl.on_coordinates hb b i
  simpa using Weyl.scale_F (s:=(1:ℂ)) (p:=p) (ε:=ε) (b:=b) (b':=w b) hε hread

end KMActualCartan81

namespace NativeActualPrintedKMLinearComparison81
variable (a : NativeActualPrintedKMLinearComparison81)

/-- The exact finite certificate uses the *same* chosen signed
normalization as the computed source and target. -/
def HasResidualDiagramMarking81 : Prop :=
  ∃ (w : Weyl.GL ℂ) (ε : ℤ), Weyl.WeylMap w ∧ (ε=1∨ε= -1) ∧
    (∀ i j,w (a.lift (Weyl.basis j)) i =
      a.c*(if i=j then (if i=(4:Fin 5) then (ε:ℂ) else 1) else 0)) ∧
    ∀ b : Weyl.Vec ℂ,Weyl.orbitProduct (w b)=Weyl.orbitProduct b ∧
      Weyl.familyF (w b)=Weyl.familyF b

theorem actualResidualDiagramMarkingCertificate81 : a.HasResidualDiagramMarking81 := by
  let p := a.marking.val.1
  let e := a.marking.val.2
  let d := actualD5RemainingDiagramSign81 e
  let t : Fin 5 → ℤ := fun i=>d i*e i
  have he : ∀ i,e i=1∨e i= -1 := a.marking.property.1
  have ht (i : Fin 5) : t i=1∨t i= -1 := by
    change d i*e i=1∨d i*e i= -1
    have hd : d i=1∨d i= -1 := actualD5RemainingDiagramSignIsSign81 e he i
    rcases hd with hd|hd <;> rcases he i with hi|hi <;> norm_num [hd,hi]
  have hE : (∏ i,t i)=1 := by
    change (∏ i,d i*e i)=1
    rw [Finset.prod_mul_distrib]
    change (∏ i,actualD5RemainingDiagramSign81 e i)*∏ i,e i=1
    rw [actualD5RemainingDiagramSignProduct81]
    rcases actualD5IntegerSignProduct81 e he with h|h <;> norm_num [h]
  have hL : ∀ i j,a.L i j=a.c*(if i=p j then (e j:ℂ) else 0) := a.marking.property.2.1
  let w := actualD5NativeRowSignedGL81 p t ht
  have hw : Weyl.WeylMap w := actualD5NativeRowSignedGLIsWeyl81 p t ht hE
  refine ⟨w,∏ j,e j,hw,actualD5IntegerSignProduct81 e he,?_,
    fun b=>actualD5NativeWeylPreservesLiteralQuotient81 w hw b⟩
  intro i j
  change actualD5NativeRowSignedGL81 p t ht (a.lift (Weyl.basis j)) i=_
  rw [actualD5NativeRowSignedGLApply81]
  change (t i:ℂ)*a.L (p i) j=_
  rw [hL]
  by_cases hij : i=j
  · subst j
    have hpow : (e i:ℂ)^2=1 := actualD5IntSignSquare81 _ (he i)
    have hmul : (t i:ℂ)*(a.c*(e i:ℂ))=a.c*(d i:ℂ) := by
      change ((d i*e i:ℤ):ℂ)*(a.c*(e i:ℂ))=_
      push_cast
      calc
        _ = a.c*(d i:ℂ)*(e i:ℂ)^2 := by ring
        _ = _ := by rw [hpow,mul_one]
    calc
      _ = (t i:ℂ)*(a.c*(e i:ℂ)) := by simp
      _ = a.c*(d i:ℂ) := hmul
      _ = _ := by
        by_cases h4 : i=(4:Fin 5) <;> simp [d,actualD5RemainingDiagramSign81,h4]
  · have hn : p i≠p j := fun h=>hij (p.injective h)
    simp [hij,hn]

end NativeActualPrintedKMLinearComparison81

#print axioms KMActualCartan81.actualD5NativeRowSignedGLApply81
#print axioms KMActualCartan81.actualD5NativeRowSignedGLIsWeyl81
#print axioms KMActualCartan81.actualD5NativeWeylPreservesLiteralQuotient81
#print axioms NativeActualPrintedKMLinearComparison81.actualResidualDiagramMarkingCertificate81
end HigherReconstruction.D5ActualAffine
end
