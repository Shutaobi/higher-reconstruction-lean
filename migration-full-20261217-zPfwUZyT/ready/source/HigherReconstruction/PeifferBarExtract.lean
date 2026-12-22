import HigherReconstruction.PeifferBarRing

/-!
# Decoding a general two-term transition

A graded array has no nonzero coefficient of arity ≥3. Its value at
the empty word is *not* constrained; it does not enter the expansion.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

variable {A M Λ D C : Type u}
  [Ring A] [Ring Λ] [Algebra k A] [Algebra k Λ]
  [AddCommGroup M] [Module k M] [AddCommGroup D] [Module k D]
  [CommRing C] [Module C M] [SMulCommClass C k M]

open PeifferLinear PeifferBridge

variable (P : Chart k A M) (Q : Chart k Λ D)

theorem Chart.pureOdd (y : Letters k P.Idx)
    (onlyOdd : ∀ i ∈ y.support, P.g i ≠ -1) : (P.ev y).1 = 0 := by
  apply P.e.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  have z : y (Sum.inl i) = 0 := by
    by_contra hn
    exact onlyOdd _ (Finsupp.mem_support_iff.mpr hn) rfl
  have e := congrArg (fun v : Letters k P.Idx => v (Sum.inl i)) (P.ev.symm_apply_apply y)
  exact e.trans z

theorem Chart.pureEven (y : Letters k P.Idx)
    (onlyEven : ∀ i ∈ y.support, P.g i ≠ -2) : (P.ev y).2 = 0 := by
  apply P.l.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  have z : y (Sum.inr i) = 0 := by
    by_contra hn
    exact onlyEven _ (Finsupp.mem_support_iff.mpr hn) rfl
  have e := congrArg (fun v : Letters k P.Idx => v (Sum.inr i)) (P.ev.symm_apply_apply y)
  exact e.trans z

namespace Decode
variable (f : List P.Idx → Letters k Q.Idx)

def into : (A × M) →ₗ[k] Words k P.Idx := letter.comp P.ev.symm.toLinearMap

def first : (A × M) →ₗ[k] Λ × D :=
  Q.ev.toLinearMap.comp ((unary f).comp P.ev.symm.toLinearMap)

def second : (A × M) →ₗ[k] (A × M) →ₗ[k] Λ × D :=
  LinearMap.mk₂ k
    (fun x y => Q.ev (taylor f (into P x * into P y)))
    (by intros;simp only [map_add,add_mul])
    (by intros;simp only [map_smul,smul_mul_assoc])
    (by intros;simp only [map_add,mul_add])
    (by intros;simp only [map_smul,mul_smul_comm])

def coeff : Coeff k (A × M) (Λ × D) := ⟨first P Q f,second P Q f,0⟩

theorem first_base (i : P.Idx) : first P Q f (P.elt i) = Q.ev (f [i]) := by
  simp [first,Chart.elt]

theorem second_base (i j : P.Idx) :
    second P Q f (P.elt i) (P.elt j) = Q.ev (f [i,j]) := by
  simp only [second,LinearMap.mk₂_apply,into,LinearMap.comp_apply,LinearEquiv.coe_coe,
    Chart.elt,LinearEquiv.symm_apply_apply,letter_single,one_smul,← word_append,taylor_word]
  rfl

theorem second_odd (gr : Graded P.g Q.g f) (i j : P.Idx) :
    (second P Q f (P.elt i) (P.elt j)).1 = 0 := by
  rw [second_base]
  apply Q.pureOdd
  intro b hb
  have eq := gr [i,j] (by simp) b hb
  have lo := degree_le_length P.g (fun r => (P.two r).2) [i,j]
  simp only [List.length_cons,List.length_nil] at lo
  omega

theorem later (gr : Graded P.g Q.g f) (w : List P.Idx) (hw : 3 ≤ w.length) : f w = 0 := by
  apply Finsupp.ext
  intro i
  rw [Finsupp.zero_apply]
  by_contra nz
  have eq := gr w (by intro e;rw [e] at hw;contradiction) i (Finsupp.mem_support_iff.mpr nz)
  have lo := degree_le_length P.g (fun r => (P.two r).2) w
  have hi := Q.two i
  omega

theorem recover (gr : Graded P.g Q.g f) (w : List P.Idx) (ne : w ≠ []) :
    Coeff.raw P Q (coeff P Q f) w = f w := by
  match w with
  | [i] => simp [Coeff.raw,coeff,first_base]
  | [i,j] => simp [Coeff.raw,coeff,second_base]
  | [i,j,l] => simp [Coeff.raw,coeff,later P Q f gr _ (by simp : 3 ≤ [i,j,l].length)]
  | i::j::l::r::s => exact (later P Q f gr _ (by simp)).symm

theorem expand_recover (gr : Graded P.g Q.g f) :
    expand (Coeff.raw P Q (coeff P Q f)) = expand f := by
  apply ext_word
  intro w
  rw [expand_word,expand_word]
  congr 1
  apply List.map_congr_left
  intro p hp
  congr 1
  apply List.map_congr_left
  intro s hs
  exact congrArg letter (recover P Q f gr s ((cut_blocks hp).2 s hs))

end Decode
#print axioms Decode.expand_recover
#print axioms Decode.second_odd
end HigherReconstruction.PeifferBar

