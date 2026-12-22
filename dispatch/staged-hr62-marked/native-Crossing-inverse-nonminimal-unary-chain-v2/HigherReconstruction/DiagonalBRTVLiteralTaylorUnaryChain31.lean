import HigherReconstruction.HHPrimitiveBinary
import HigherReconstruction.HHPrimitiveWindowTop

/-! At possibly nonminimal uncurved endpoints, the unary piece of the
literal A-infinity bar arrow is a cochain map. No strict unitality is
used; this is the version needed for the published actual inverse. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
universe u v w
variable {k : Type u} [Field k] {A : Type v} {B : Type w}
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 125000

private theorem localExpandLetter31 {Y : Type*} {Z : Type*}
    (a : List Y → Letters k Z) (x : Letters k Y) :
    expand a (letter x) = letter (unary a x) := by
  have e : (expand a).comp letter = letter.comp (unary a) := by
    apply Finsupp.lhom_ext
    intro i c
    have t : unary a (Finsupp.single i c) = c • a [i] :=
      Finsupp.linearCombination_single k c i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,letter_single,map_smul,t,map_smul,expand_singleton]
  exact LinearMap.congr_fun e x

private theorem localCorestrictLetter31 {Z : Type*} (x : Letters k Z) :
    corestrict (letter x) = x := by
  have e : (corestrict (k:=k) (A:=Z)).comp letter = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i c
    simp only [LinearMap.comp_apply,letter_single,map_smul,corestrict_word,LinearMap.id_apply,
      Finsupp.smul_single',mul_one]
  exact LinearMap.congr_fun e x

theorem literalInsertion_letter31
    (g : A → ℤ) (r : List A → Letters k A) (x : Letters k A) :
    insertionBar g r (letter x) = letter (unary r x) := by
  have e : (insertionBar g r).comp letter = letter.comp (unary r) := by
    apply Finsupp.lhom_ext
    intro i a
    have u : unary r (Finsupp.single i a) = a • r [i] :=
      Finsupp.linearCombination_single k a i
    have w : insertionBar g r (word [i]) = letter (r [i]) := by
      rw [insertionBar_word,show insertionSites [i] = [([], [i], [])] from rfl]
      simp [insertAt,degree,sign_zero,word_nil]
    rw [LinearMap.comp_apply,LinearMap.comp_apply,letter_single,map_smul,u,map_smul,w]
  exact LinearMap.congr_fun e x

theorem literalTaylor_unary_comm31
    {g : A → ℤ} {h : B → ℤ} {r : List A → Letters k A} {s : List B → Letters k B}
    {a : List A → Letters k B}
    (chain : (expand a).comp (insertionBar g r) = (insertionBar h s).comp (expand a))
    (x : Letters k A) : unary a (unary r x) = unary s (unary a x) := by
  have e := LinearMap.congr_fun chain (letter x)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,literalInsertion_letter31 g r x,
    localExpandLetter31 a (unary r x),localExpandLetter31 a x,
    literalInsertion_letter31 h s (unary a x)] at e
  simpa only [localCorestrictLetter31] using (congrArg (corestrict (k:=k) (A:=B)) e)

#print axioms literalInsertion_letter31
#print axioms literalTaylor_unary_comm31
end HigherReconstruction.Characteristic.Unfold
