import HigherReconstruction.HHBarCharRaw

/-!
# The surviving terms in the projection of the bar square

Every insertion decreases length by at most one. In lengths one, two
and three the sites are written out, including the Koszul prefix signs.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}


namespace RawDG

variable (D : RawDG k g)

def project : Words k A →ₗ[k] Letters k A := corestrict.comp D.b

theorem project_word (w : List A) : D.project (word w) = D.m w := congrFun D.b_read w

theorem project_long {v : Words k A} (h : v ∈ AtLeast k A 3) : D.project v = 0 :=
  linear_kill D.project (P:=fun w => 3 ≤ w.length)
    (fun w hw => (D.project_word w).trans (D.higher w hw)) h

theorem big_word (w : List A) (h : 4 ≤ w.length) : D.project (D.b (word w)) = 0 := by
  rw [b,insertionBar_word,map_list_sum,List.map_map]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨⟨l,m,r⟩,hm,rfl⟩ := List.mem_map.mp hy
  obtain ⟨eq,_⟩ := mem_insertionSites.mp hm
  subst w
  simp only [Function.comp_apply,insertAt,map_smul]
  by_cases len : 3 ≤ m.length
  · simp [D.higher m len]
  rw [D.project_long,smul_zero]
  have hl : word (k:=k) l ∈ AtLeast k A l.length := supported_word le_rfl
  have hr : word (k:=k) r ∈ AtLeast k A r.length := supported_word le_rfl
  rw [List.length_append,List.length_append] at h
  exact atLeast_mono (atLeast_mul (atLeast_mul hl (atLeast_letter _)) hr) (by omega)

theorem project_letter (x : Letters k A) :
    D.project (letter x) = -D.d x := by
  have h : D.project.comp letter = -D.d := by
    apply Finsupp.lhom_ext
    intro i r
    rw [show Finsupp.single i r = r • Finsupp.single i (1:k) by
      rw [Finsupp.smul_single',mul_one],map_smul,map_smul]
    apply congrArg (fun z => r • z)
    rw [LinearMap.comp_apply,letter_single,one_smul,LinearMap.neg_apply,D.project_word]
    rfl
  exact LinearMap.congr_fun h x

theorem project_product (x y : Letters k A) (i : ℤ) (hx : ∀ a ∈ x.support, g a = i) :
    D.project (letter x * letter y) = koszulSign k i • D.mul x y := by
  have e : ∀ a b, D.project (word [a,b]) =
      koszulSign k (g a) • D.mul (Finsupp.single a 1) (Finsupp.single b 1) :=
    fun a b => D.project_word [a,b]
  rw [signed_binary D.project g D.mul e,parityLetter_grade g i x hx,
    map_smul,LinearMap.smul_apply]

theorem project_front (x : Letters k A) (j : A) (i : ℤ) (hx : ∀ a ∈ x.support, g a = i) :
    D.project (letter x * word [j]) = koszulSign k i • D.mul x (Finsupp.single j 1) := by
  simpa only [letter_single,one_smul] using D.project_product x (Finsupp.single j 1) i hx

theorem project_back (i : A) (x : Letters k A) :
    D.project (word [i] * letter x) = koszulSign k (g i) • D.mul (Finsupp.single i 1) x := by
  have h (j : A) (hj : j ∈ (Finsupp.single i (1:k)).support) : g j = g i :=
    congrArg g ((Finsupp.mem_support_single j i _).mp hj).1
  simpa only [letter_single,one_smul] using D.project_product (Finsupp.single i 1) x (g i) h

theorem unary_word (i : A) :
    D.b (word [i]) = letter (D.m [i]) := by
  rw [b,insertionBar_word,show insertionSites [i] = [([],[i],[])] from rfl]
  simp [insertAt,degree,sign_zero,word_nil]

theorem binary_word (i j : A) :
    D.b (word [i,j]) = letter (D.m [i]) * word [j] + (letter (D.m [i,j]) +
      koszulSign k (g i) • (word [i] * letter (D.m [j]))) := by
  rw [b,insertionBar_word,
    show insertionSites [i,j] = [([],[i],[j]),([],[i,j],[]),([i],[j],[])] from rfl]
  simp [insertAt,degree,sign_zero,word_nil]

theorem ternary_word (i j l : A) :
    D.project (D.b (word [i,j,l])) =
      D.project (letter (D.m [i,j]) * word [l]) +
      koszulSign k (g i) • D.project (word [i] * letter (D.m [j,l])) := by
  have left : D.project (letter (D.m [i]) * word [j,l]) = 0 :=
    D.project_long (atLeast_mul (atLeast_letter _) (n:=1) (m:=2) (supported_word le_rfl))
  have mid : D.project (word [i] * letter (D.m [j]) * word [l]) = 0 :=
    D.project_long (atLeast_mul (n:=2) (m:=1)
      (atLeast_mul (n:=1) (m:=1) (supported_word le_rfl) (atLeast_letter _)) (supported_word le_rfl))
  have right : D.project (word [i,j] * letter (D.m [l])) = 0 :=
    D.project_long (atLeast_mul (n:=2) (m:=1) (supported_word le_rfl) (atLeast_letter _))
  rw [b,insertionBar_word,
    show insertionSites [i,j,l] =
      [([],[i],[j,l]),([],[i,j],[l]),([],[i,j,l],[]),([i],[j],[l]),
        ([i],[j,l],[]),([i,j],[l],[])] from rfl]
  simp [insertAt,degree,sign_zero,word_nil,D.higher [i,j,l] (by simp),left,mid,right]

#print axioms big_word
#print axioms unary_word
#print axioms binary_word
#print axioms ternary_word
end RawDG
end HigherReconstruction.Characteristic
