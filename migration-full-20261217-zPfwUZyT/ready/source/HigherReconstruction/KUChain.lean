import HigherReconstruction.DiagonalSelectedBarArrow
import HigherReconstruction.HHBarMap

/-! Reading the actual length-one and length-two Taylor rows of one
chosen rectification. Source unary need not vanish on all words:
a twisted complex is not generally minimal. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
universe u v w
variable {k : Type u} [Field k] {B : Type v} {C : Type w}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 5000

/-- One fixed suspended comparison, including all its Taylor rows.
Only its chain equation will be used; no assumption of strict product
preservation on cycles or of a given return homotopy. -/
structure Rectifier (k : Type u) [Field k] (B : Type v) (C : Type w) where
  g : B → ℤ
  j : C → ℤ
  source : Ops k B
  target : Ops k C
  F : List B → Letters k C
  chain : CoalChain g j source target F

namespace Rectifier

def tensor (k : Type u) [Field k] (B : Type v) :
    Letters k B →ₗ[k] Letters k B →ₗ[k] Words k B :=
  (LinearMap.mul k (Words k B)).compl₁₂ letter letter

def pair (f : List B → Letters k C) : Letters k B →ₗ[k] Letters k B →ₗ[k] Letters k C :=
  (tensor k B).compr₂ (taylor f)

theorem tensor_single (i j : B) :
    tensor k B (Finsupp.single i 1) (Finsupp.single j 1) = word [i,j] := by
  change letter (Finsupp.single i (1:k)) * letter (Finsupp.single j (1:k)) = _
  rw [letter_single,letter_single,one_smul,one_smul,← word_append]
  rfl

theorem pair_single (f : List B → Letters k C) (i j : B) :
    pair f (Finsupp.single i 1) (Finsupp.single j 1) = f [i,j] := by
  rw [pair,LinearMap.compr₂_apply,tensor_single,taylor_word]

theorem by_pair {V : Type*} [AddCommGroup V] [Module k V]
    {u v : Letters k B →ₗ[k] Letters k B →ₗ[k] V}
    (test : ∀ i j : B, u (Finsupp.single i 1) (Finsupp.single j 1) =
        v (Finsupp.single i 1) (Finsupp.single j 1)) : u = v := by
  apply Finsupp.lhom_ext
  intro i r
  apply Finsupp.lhom_ext
  intro j s
  rw [show Finsupp.single i r = r • Finsupp.single i (1:k) by simp,
      show Finsupp.single j s = s • Finsupp.single j (1:k) by simp]
  simp only [map_smul,LinearMap.smul_apply,test]

theorem expand_pair (f : List B → Letters k C) (x y : Letters k B) :
    expand f (tensor k B x y) =
      tensor k C (unary f x) (unary f y) + letter (pair f x y) := by
  have H : (tensor k B).compr₂ (expand f) =
      (tensor k C).compl₁₂ (unary f) (unary f) + (pair f).compr₂ letter := by
    apply by_pair
    intro i j
    simp only [LinearMap.compr₂_apply,LinearMap.compl₁₂_apply,LinearMap.add_apply,
      tensor_single,pair_single,unary_single]
    change expand f (word [i,j]) = letter (f [i]) * letter (f [j]) + _
    rw [expand_word,show cuts [i,j] = [[[i],[j]],[[i,j]]] from rfl]
    simp
  exact LinearMap.congr_fun (LinearMap.congr_fun H x) y

theorem ins_pair (g : B → ℤ) (m : Ops k B) (x y : Letters k B) :
    insertionBar g m (tensor k B x y) =
      tensor k B (unary m x) y + (letter (pair m x y) +
      tensor k B (parityLetter g x) (unary m y)) := by
  have H : (tensor k B).compr₂ (insertionBar g m) =
      (tensor k B).compl₁₂ (unary m) LinearMap.id +
      ((pair m).compr₂ letter + (tensor k B).compl₁₂ (parityLetter g) (unary m)) := by
    apply by_pair
    intro i j
    have P : parityLetter g (Finsupp.single i (1:k)) =
        koszulSign k (g i) • Finsupp.single i 1 :=
      parityLetter_grade g (g i) _ fun b hb =>
        congrArg g ((Finsupp.mem_support_single b i _).mp hb).1
    simp only [LinearMap.compr₂_apply,LinearMap.compl₁₂_apply,LinearMap.add_apply,
      LinearMap.id_apply,tensor_single,pair_single,unary_single,P,map_smul,LinearMap.smul_apply]
    rw [insertionBar_word,
      show insertionSites [i,j] = [([],[i],[j]),([],[i,j],[]),([i],[j],[])] from rfl]
    simp [tensor,insertAt,degree,show koszulSign k 0 = 1 by simp [koszulSign],word_nil,letter_single]
  exact LinearMap.congr_fun (LinearMap.congr_fun H x) y

theorem ins_closed (g : B → ℤ) (m : Ops k B) {x y : Letters k B}
    (hx : unary m x = 0) (hy : unary m y = 0) :
    insertionBar g m (tensor k B x y) = letter (pair m x y) := by
  rw [ins_pair,hx,hy,map_zero,LinearMap.zero_apply,map_zero,add_zero,zero_add]

theorem ins_one (g : B → ℤ) (m : Ops k B) (x : Letters k B) :
    insertionBar g m (letter x) = letter (unary m x) := by
  have h : (insertionBar g m).comp letter = letter.comp (unary m) := by
    apply Finsupp.lhom_ext
    intro i r
    rw [show Finsupp.single i r = r • Finsupp.single i (1:k) by simp,map_smul,map_smul]
    simp only [LinearMap.comp_apply,letter_single,one_smul,unary_single]
    rw [insertionBar_word,show insertionSites [i] = [([],[i],[])] from rfl]
    simp [insertAt,degree,show koszulSign k 0 = 1 by simp [koszulSign],word_nil]
  exact LinearMap.congr_fun h x

theorem expansion_one (f : List B → Letters k C) (x : Letters k B) :
    expand f (letter x) = letter (unary f x) := by
  have h : (expand f).comp letter = letter.comp (unary f) := by
    apply Finsupp.lhom_ext
    intro i r
    simp [letter_single,unary]
  exact LinearMap.congr_fun h x

theorem taylor_one (f : List B → Letters k C) (x : Letters k B) :
    taylor f (letter x) = unary f x := by
  have h : (taylor f).comp letter = unary f := by
    apply Finsupp.lhom_ext
    intro i r
    simp [letter_single,taylor_word,unary]
  exact LinearMap.congr_fun h x

variable (Z : Rectifier k B C)

theorem equation (w : Words k B) :
    taylor Z.F (insertionBar Z.g Z.source w) = taylor Z.target (expand Z.F w) := by
  have e : (expand Z.F).comp (insertionBar Z.g Z.source) =
      (insertionBar Z.j Z.target).comp (expand Z.F) := ext_word Z.chain
  rw [← corestrict_expand,← BarNormalizedDefect.corestrict_insertion Z.j,
    LinearMap.comp_apply,LinearMap.comp_apply]
  exact congrArg corestrict (LinearMap.congr_fun e w)

theorem one (x : Letters k B) :
    unary Z.F (unary Z.source x) = unary Z.target (unary Z.F x) := by
  have e := Z.equation (letter x)
  rwa [ins_one,taylor_one,expansion_one,taylor_one] at e

theorem two {x y : Letters k B}
    (hx : unary Z.source x = 0) (hy : unary Z.source y = 0) :
    unary Z.F (pair Z.source x y) =
      pair Z.target (unary Z.F x) (unary Z.F y) + unary Z.target (pair Z.F x y) := by
  have e := Z.equation (tensor k B x y)
  rw [ins_closed _ _ hx hy,taylor_one,expand_pair,map_add,taylor_one] at e
  exact e

#print axioms Rectifier
#print axioms tensor
#print axioms pair
#print axioms tensor_single
#print axioms pair_single
#print axioms by_pair
#print axioms expand_pair
#print axioms ins_pair
#print axioms ins_closed
#print axioms ins_one
#print axioms expansion_one
#print axioms taylor_one
#print axioms equation
#print axioms one
#print axioms two
end Rectifier
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
