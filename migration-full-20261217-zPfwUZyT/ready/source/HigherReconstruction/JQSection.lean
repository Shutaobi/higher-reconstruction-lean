import HigherReconstruction.JQForget

/-!
# The representative in Λ, before projection to Λ/ΛeΛ

The unary coefficient makes a literal section of the given ordinary
projection. It is linear; no multiplicative lift of that quotient is asserted.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open BarTriangular BarCoderivation BarVariation BarMarked
  BarBianchi BarDesuspension BarStageRestriction BarNormalizedDefect
  BarConcreteLifting HHBarMap HHArityCone
open HHPrimitive HHPrimitive.COS
universe u
variable {k R I : Type u} [Field k] [Ring R] [Algebra k R]
  {U : Model k I R}
set_option maxHeartbeats 1100000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 170000

open PeifferLinear PeifferBridge TwoTerm Adjoined
variable {Λ : Type u} [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)
  [Nontrivial W.words.fragment.H0]
namespace Input
variable (s : Input W)

def representative : s.model.zeroLetters →ₗ[k] W.Q :=
  (Adjoined.basis W).ev.toLinearMap.comp ((unary s.f).comp s.model.zeroLetters.subtype)

theorem representative_mem (x : s.model.zeroLetters) :
    representative W s x ∈ W.piece 0 := by
  let p := ((Adjoined.basis W).strict (Adjoined.augmentation W)).cycles 0
    (COS.unaryLift (COS.taylor (presentation W) s.transition) s.minimal (-1) x)
  have h := p.property.1
  change (presentation W).taylorQ s.transition (letter x.val) ∈ W.signedPiece 0 at h
  rw [COS.taylor_letter,W.signed_nonpos (le_refl _)] at h
  exact h

def coefficient : s.model.zeroLetters →ₗ[k] Λ := W.out0.comp (representative W s)

theorem recovers (x : s.model.zeroLetters) :
    W.i (coefficient W s x) = representative W s x := by
  let y : W.piece 0 := ⟨_,representative_mem W s x⟩
  have h := W.degree0.apply_symm_apply y
  rw [W.degree0_inv] at h
  exact congrArg Subtype.val h

theorem quotient (x : s.model.zeroLetters) :
    W.words.fragment.q (coefficient W s x) = s.model.zeroCoordinates x := by
  rw [← aug_coeff,recovers]
  rfl

def sectionMap : W.words.fragment.H0 →ₗ[k] Λ :=
  (coefficient W s).comp (LinearEquiv.ofBijective _ (bijective W s)).symm.toLinearMap

theorem split (a : W.words.fragment.H0) :
    W.words.fragment.q (sectionMap W s a) = a := by
  rw [sectionMap,LinearMap.comp_apply,quotient]
  exact (LinearEquiv.ofBijective _ (bijective W s)).apply_symm_apply a

theorem sectionUnit : sectionMap W s 1 = 1 := by
  have e : Finsupp.single s.unit (1:k) ∈ s.model.zeroLetters := by
    apply (s.model.mem_zeroLetters _).mpr
    intro i hi
    rw [(Finsupp.mem_support_single i s.unit (1:k)).mp hi |>.1]
    exact s.unitGrade
  let z : s.model.zeroLetters := ⟨_,e⟩
  let E := LinearEquiv.ofBijective _ (bijective W s)
  have q : E z = 1 := s.projUnit
  have iz : E.symm 1 = z := by rw [← q,LinearEquiv.symm_apply_apply]
  change W.out0 ((Adjoined.basis W).ev (unary s.f (E.symm 1).val)) = 1
  rw [iz]
  change W.out0 ((Adjoined.basis W).ev (unary s.f (Finsupp.single s.unit 1))) = 1
  rw [unary_single,s.strict.unit]
  change W.out0 ((Adjoined.basis W).ev (Finsupp.single (Adjoined.basis W).u₀ 1)) = 1
  rw [COS.HomBasis.one_ev]
  exact (congrArg W.out0 (map_one W.i).symm).trans (W.out0_i 1)

#print axioms representative_mem
#print axioms recovers
#print axioms quotient
#print axioms split
#print axioms sectionUnit
end Input
end HigherReconstruction.PeifferBar.NCCR
