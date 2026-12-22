import HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeChildReflection31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualCanonicalChildCenters31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualInverseChildConjugate31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalChartRatiosNeighborhood31
import Mathlib.Tactic.Linarith

/-! Sign stratification on the actual child orbit index of an invariant
canonical parent. It uses the native centre read in that parent.
Its reflection reverses exactly the imaginary sign, and the zero
slice is exactly the set of children fixed by that reflection. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWNativeChildCenterAt31 (w₀ : CF31ARRTWEllipsoidProduct31 b n)
    (P : CF31ARRTWRetainedSubset31 b n) (C : CF31ARRTWNativeChildrenAt31 w₀ P.val) : ℝ × ℝ :=
  cf31ARRTWChildCenterIn31 P C.val (cf31ARRTWOriginalChildren_proper31 _ _ _ C.property).2.1 w₀

theorem cf31ARRTWNativeChildCenter_injective31 (w₀ : CF31ARRTWEllipsoidProduct31 b n)
    (P : CF31ARRTWRetainedSubset31 b n) (hP : P.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀) :
    Function.Injective (cf31ARRTWNativeChildCenterAt31 w₀ P) := by
  intro C D e
  by_contra ne
  have neq : C.val ≠ D.val := fun h => ne (Subtype.ext h)
  obtain ⟨i,hi⟩ := cf31ARRTWCanonicalMaximalChild_eqFibre31 w₀ P hP C.val C.property
    (cf31ARRTWCanonicalMaximalChild_nonempty31 w₀ P C.val C.property)
  obtain ⟨j,hj⟩ := cf31ARRTWCanonicalMaximalChild_eqFibre31 w₀ P hP D.val D.property
    (cf31ARRTWCanonicalMaximalChild_nonempty31 w₀ P D.val D.property)
  have h : (w₀ P).val i ≠ (w₀ P).val j :=
    fun h => neq (hi.trans ((cf31ARRTWCollisionChild_congr31 w₀ P i j h).trans hj.symm))
  exact (cf31ARRTWActualCanonicalChildCenters_ne31 w₀ P C.val D.val C.property D.property i j hi hj h) e

theorem cf31ARRTWNativeChildCenter_readReflection31 (w₀ : CF31ARRTWEllipsoidProduct31 b n)
    (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n) (P : CF31ARRTWRetainedSubset31 b n)
    (inv : P.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = P.val)
    (C : CF31ARRTWNativeChildrenAt31 w₀ P.val) :
    cf31ARRTWNativeChildCenterAt31 w₀ P (cf31ARRTWNativeChildReflection31 w₀ hw₀ P.val inv C) =
      bar (cf31ARRTWNativeChildCenterAt31 w₀ P C) := by
  let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
  let Q := cf31ARRTWRetainedImage31 f P
  have eq : Q = P := Subtype.ext inv
  let h := (cf31ARRTWOriginalChildren_proper31 _ _ _ C.property).2.1
  have hQ : C.val.map f ⊆ Q.val := by
    intro j hj
    obtain ⟨i,hi,e⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨i,h hi,e⟩
  have hR : cf31ARRTWChildCenterIn31 Q (C.val.map f) hQ w₀ =
      bar (cf31ARRTWChildCenterIn31 P C.val h w₀) :=
    (cf31ARRTWActualInverseChild_conjugate31 w₀ hw₀ P C.val h).1
  have he {Q P' : CF31ARRTWRetainedSubset31 b n}
      (e : Q = P') (S : Finset (CFDoubleLabels31 b n))
      (q : S ⊆ Q.val) (p : S ⊆ P'.val) :
      cf31ARRTWChildCenterIn31 Q S q w₀ = cf31ARRTWChildCenterIn31 P' S p w₀ := by
    subst P'
    rfl
  exact (he eq _ hQ _).symm.trans hR

theorem cf31ARRTWNativeChildCenter_realIffFixed31 (w₀ : CF31ARRTWEllipsoidProduct31 b n)
    (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n) (P : CF31ARRTWRetainedSubset31 b n)
    (hP : P.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀)
    (inv : P.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = P.val)
    (C : CF31ARRTWNativeChildrenAt31 w₀ P.val) :
    (cf31ARRTWNativeChildCenterAt31 w₀ P C).2 = 0 ↔
      cf31ARRTWNativeChildReflection31 w₀ hw₀ P.val inv C = C := by
  let a := cf31ARRTWNativeChildCenterAt31 w₀ P C
  have hr := cf31ARRTWNativeChildCenter_readReflection31 w₀ hw₀ P inv C
  constructor
  · intro h
    have e : bar a = a := by
      apply Prod.ext
      · rfl
      · change -a.2 = a.2
        rw [show a.2 = 0 from h,neg_zero]
    exact (cf31ARRTWNativeChildCenter_injective31 w₀ P hP) (hr.trans e)
  · intro e
    rw [e] at hr
    have h : a.2 = -a.2 := congrArg Prod.snd hr
    linarith only [h]

#print axioms cf31ARRTWNativeChildCenter_injective31
#print axioms cf31ARRTWNativeChildCenter_readReflection31
#print axioms cf31ARRTWNativeChildCenter_realIffFixed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
