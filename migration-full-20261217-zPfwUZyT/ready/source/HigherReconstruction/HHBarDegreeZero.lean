import HigherReconstruction.HHBarNormalGrading
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# §4: the degree-zero coefficient algebra is the actual cohomology

The strict dg projection factors through the two-sided ideal d(Q⁻¹)
of Q⁰. When the chosen minimal-cohomology coordinates identify their
degree-zero part with R and the A∞ map is a quasi-isomorphism, the
induced algebra map H⁰(Q) → R is bijective. This identification is
independent of the Ext and K-projective arguments.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


namespace DGSide

variable (P)

def degreeZero : Subalgebra k Q where
  carrier := P.weight 0
  zero_mem' := Submodule.zero_mem _
  one_mem' := P.one_weight
  add_mem' := Submodule.add_mem _
  mul_mem' := by
    intro x y hx hy
    exact P.mul_grade (i:=0) (j:=0) hx hy
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c P.one_weight

theorem degreeZero_cycle (x : P.degreeZero) : P.dQ x.val = 0 := by
  have h := P.dQ_grade (j:=0) (x:=x.val) x.property
  rwa [P.nonpositive (by decide),Submodule.mem_bot] at h

def boundaries : Ideal P.degreeZero where
  carrier := {x | ∃ y ∈ P.weight (-1), P.dQ y = x.val}
  zero_mem' := ⟨0,Submodule.zero_mem _,map_zero _⟩
  add_mem' := by
    rintro a b ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    exact ⟨x+y,Submodule.add_mem _ hx hy,by rw [map_add,ex,ey]; rfl⟩
  smul_mem' := by
    rintro z a ⟨x,hx,ex⟩
    refine ⟨z.val*x,?_,?_⟩
    · simpa only [zero_add] using P.mul_grade (i:=0) (x:=z.val) z.property hx
    · rw [P.dQ_leibniz (i:=0) (x:=z.val) z.property,degreeZero_cycle,ex,
         sign_zero,one_smul,zero_mul,zero_add]
      rfl

instance boundaries_two_sided : P.boundaries.IsTwoSided where
  mul_mem_of_left := by
    rintro a z ⟨x,hx,ex⟩
    refine ⟨x*z.val,?_,?_⟩
    · simpa only [add_zero] using P.mul_grade (j:=0) (y:=z.val) hx z.property
    · rw [P.dQ_leibniz hx,degreeZero_cycle,ex,mul_zero,smul_zero,add_zero]
      rfl

abbrev HZero := P.degreeZero ⧸ P.boundaries

noncomputable def classZero : P.degreeZero →ₐ[k] P.HZero :=
  Ideal.Quotient.mkₐ k P.boundaries

theorem classZero_surjective : Function.Surjective P.classZero := Ideal.Quotient.mkₐ_surjective _ _

theorem classZero_boundary (x : P.degreeZero) :
    P.classZero x = 0 ↔ ∃ y ∈ P.weight (-1), P.dQ y = x.val :=
  Ideal.Quotient.eq_zero_iff_mem (I:=P.boundaries)

noncomputable def projectHZero : P.HZero →ₐ[k] R :=
  Ideal.Quotient.liftₐ P.boundaries (P.π.comp P.degreeZero.val) (by
    rintro x ⟨y,_,e⟩
    change P.π x.val = 0
    rw [← e,P.π_dQ])

theorem projectHZero_class (x : P.degreeZero) :
    P.projectHZero (P.classZero x) = P.π x.val := rfl

theorem pure_desuspension {i : ℤ} {x : Q} (hx : x ∈ P.weight i) :
    ∀ a ∈ (P.unsuspend.symm x).support, M.g a = i-1 := by
  have h : P.weight i ≤ LinearMap.ker
    ((Word.weight k M.g (i-1) - LinearMap.id).comp P.unsuspend.symm.toLinearMap) := by
    apply Submodule.span_le.mpr
    rintro z ⟨a,ha,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.comp_apply,LinearEquiv.coe_coe,
      P.unsuspend.symm_apply_apply,LinearMap.sub_apply,LinearMap.id_apply,
      Word.weight_single,if_pos (by omega),sub_self]
  have e : Word.weight k M.g (i-1) (P.unsuspend.symm x) = P.unsuspend.symm x :=
    sub_eq_zero.mp (h hx)
  intro a ha
  have v := congrArg (fun z : Letters k A => z a) e
  dsimp only at v
  rw [Word.weight_val] at v
  by_contra hne
  exact Finsupp.mem_support_iff.mp ha (v.symm.trans (if_neg hne))

end DGSide

#print axioms DGSide.boundaries_two_sided
#print axioms DGSide.projectHZero_class
#print axioms DGSide.pure_desuspension
end HigherReconstruction.HHBarMap

