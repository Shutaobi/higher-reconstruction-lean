import HigherReconstruction.HHBarFreeDifferential
import HigherReconstruction.HHBarDG

/-!
# §4: actual free right-Q bar terms and the k-linear extra degeneracy

The extra degeneracy moves the final Q factor into a new suspended letter.
It is only k-linear. There is deliberately no claim of Q-linearity for it.
Here we work before normalization, and build actual maps on the full tensor
products from values on basis words.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)

noncomputable def gen (f : List A → S →ₗ[k] Q →ₗ[k] T) : FreeTerm k A S Q →ₗ[k] T :=
  TensorProduct.lift (TensorProduct.lift
    (Finsupp.linearCombination k (fun i : FreeMonoid A => f (FreeMonoid.toList i))).flip)

theorem gen_word (f : List A → S →ₗ[k] Q →ₗ[k] T) (s : S) (w : List A) (q : Q) :
    gen f ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) = f w s q := by
  let v := fun i : FreeMonoid A => f (FreeMonoid.toList i)
  change (Finsupp.linearCombination k v) (Finsupp.single (FreeMonoid.ofList w) 1) s q = _
  rw [Finsupp.linearCombination_single,one_smul]
  rfl

noncomputable def tri (x : Words k A) : S →ₗ[k] Q →ₗ[k] FreeTerm k A S Q :=
  (TensorProduct.mk k (S ⊗[k] Words k A) Q).comp ((TensorProduct.mk k S (Words k A)).flip x)

@[simp] theorem tri_apply (x : Words k A) (s : S) (q : Q) :
    tri x s q = (s ⊗ₜ[k] x) ⊗ₜ[k] q := rfl

noncomputable def middle (s : S) (q : Q) : Words k A →ₗ[k] FreeTerm k A S Q :=
  ((TensorProduct.mk k (S ⊗[k] Words k A) Q).flip q).comp (TensorProduct.mk k S (Words k A) s)

@[simp] theorem middle_apply (s : S) (q : Q) (x : Words k A) :
    middle s q x = (s ⊗ₜ[k] x) ⊗ₜ[k] q := rfl

noncomputable def basisOp (w : List A) : S →ₗ[k] Q →ₗ[k] FreeTerm k A S Q :=
  let L : S →ₗ[k] Q →ₗ[k] FreeTerm k A S Q :=
    (match w with
     | [] => 0
     | a :: r => (tri (S:=S) (Q:=Q) (word r)).comp (U.act (M.proj (Finsupp.single a 1))))
  let R' : S →ₗ[k] Q →ₗ[k] FreeTerm k A S Q :=
    (match w.reverse with
     | [] => 0
     | a :: r => -koszulSign k (degree M.g r.reverse) •
         (tri (S:=S) (Q:=Q) (word r.reverse)).compl₂ (LinearMap.mul k Q (P.unsuspend (Finsupp.single a 1))))
  tri (S:=S) (Q:=Q) (M.b (word w)) + L + R' +
    koszulSign k (degree M.g w) • (tri (S:=S) (Q:=Q) (word w)).compl₂ P.dQ

noncomputable def chainD : FreeTerm k A S Q →ₗ[k] FreeTerm k A S Q :=
  gen (basisOp P U)

theorem chainD_word (s : S) (w : List A) (q : Q) :
    chainD P U ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) = basisBoundary P U s w q := by
  rw [chainD,gen_word]
  unfold basisOp basisBoundary
  cases w with
  | nil => rfl
  | cons a r =>
    cases h : (a::r).reverse with
    | nil => simp at h
    | cons b l =>
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        neg_smul, sub_eq_add_neg]
      rfl

theorem chainD_nil (s : S) (q : Q) :
    chainD P U ((s ⊗ₜ[k] word []) ⊗ₜ[k] q) = (s ⊗ₜ[k] word []) ⊗ₜ[k] P.dQ q := by
  rw [chainD_word]
  unfold basisBoundary
  simp [Model.b, insertionBar_word,insertionSites,splits,koszulSign,degree]

theorem chainD_last (s : S) (a : A) (r l : List A) (b : A) (e : a::r = l++[b]) (q : Q) :
    chainD P U ((s ⊗ₜ[k] word (a::r)) ⊗ₜ[k] q) =
      ((s ⊗ₜ[k] M.b (word (a::r))) ⊗ₜ[k] q) +
      ((U.act (M.proj (Finsupp.single a 1)) s ⊗ₜ[k] word r) ⊗ₜ[k] q) -
      koszulSign k (degree M.g l) • ((s ⊗ₜ[k] word l) ⊗ₜ[k] (P.unsuspend (Finsupp.single b 1) * q)) +
      koszulSign k (degree M.g (a::r)) • ((s ⊗ₜ[k] word (a::r)) ⊗ₜ[k] P.dQ q) := by
  rw [chainD_word]
  unfold basisBoundary
  rw [show (a::r).reverse = b::l.reverse by rw [e,List.reverse_concat]]
  simp only [List.reverse_reverse]

/-- The action of q on the terminal Q factor. -/
noncomputable def mulQ (q : Q) : FreeTerm k A S Q →ₗ[k] FreeTerm k A S Q :=
  TensorProduct.map LinearMap.id ((LinearMap.mul k Q).flip q)

@[simp] theorem mulQ_tmul (x : S ⊗[k] Words k A) (q r : Q) :
    mulQ r (x ⊗ₜ[k] q) = x ⊗ₜ[k] (q*r) := rfl

noncomputable def augment : FreeTerm k A S Q →ₗ[k] S :=
  gen (fun w => if w.isEmpty then (U.act.comp P.π.toLinearMap).flip else 0)

@[simp] theorem augment_word (s : S) (w : List A) (q : Q) :
    augment P U ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) = if w.isEmpty then U.act (P.π q) s else 0 := by
  rw [augment,gen_word]
  cases w <;> rfl

noncomputable def inclusion : S →ₗ[k] FreeTerm k A S Q :=
  (tri (word [])).flip 1

@[simp] theorem inclusion_apply (s : S) :
    (inclusion (A:=A) (k:=k) (Q:=Q)) s = (s ⊗ₜ[k] word []) ⊗ₜ[k] (1:Q) := rfl

@[simp] theorem augment_inclusion (s : S) :
    augment P U (inclusion s) = s := by simp [U.one]

@[simp] theorem chainD_inclusion (s : S) :
    chainD P U (inclusion s) = 0 := by rw [inclusion_apply,chainD_nil,P.dQ_one,TensorProduct.tmul_zero]

/-- Insert the terminal factor in the suspended word. On the normalized
quotient the result is zero when the terminal factor is 1. -/
noncomputable def extraDegeneracy : FreeTerm k A S Q →ₗ[k] FreeTerm k A S Q :=
  gen (fun w => -koszulSign k (degree M.g w) •
    ((TensorProduct.mk k S (Words k A)).compl₂
      ((BarMarked.leftMul (word w)).comp (letter.comp P.unsuspend.symm.toLinearMap))).compr₂
        ((TensorProduct.mk k (S ⊗[k] Words k A) Q).flip 1))

theorem h_word (s : S) (w : List A) (q : Q) :
    extraDegeneracy P ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) =
      -koszulSign k (degree M.g w) •
        ((s ⊗ₜ[k] (word w * letter (P.unsuspend.symm q))) ⊗ₜ[k] (1:Q)) := by
  rw [extraDegeneracy,gen_word]
  rfl

theorem h_letter (s : S) (w : List A) (a : A) :
    extraDegeneracy P ((s ⊗ₜ[k] word w) ⊗ₜ[k] P.unsuspend (Finsupp.single a 1)) =
      -koszulSign k (degree M.g w) • ((s ⊗ₜ[k] word (w++[a])) ⊗ₜ[k] (1:Q)) := by
  rw [h_word,P.unsuspend.symm_apply_apply,letter_single,one_smul,word_append]

theorem h_grade (s : S) (j : ℤ) (x : Words k A) (hx : x ∈ Homogeneous k M.g j) (q : Q) :
    extraDegeneracy P ((s ⊗ₜ[k] x) ⊗ₜ[k] q) =
      -koszulSign k j • ((s ⊗ₜ[k] (x * letter (P.unsuspend.symm q))) ⊗ₜ[k] (1:Q)) := by
  let F := (extraDegeneracy P).comp (middle (A:=A) s q)
  let G := -koszulSign k j • (middle s (1:Q)).comp (BarMarked.rightMul (letter (P.unsuspend.symm q)))
  change F x = G x
  apply sub_eq_zero.mp
  apply linear_kill (F-G) (P := fun z => degree M.g z = j) _ hx
  intro z hz
  simp only [F,G,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    middle_apply,h_word,hz,rightMul_apply,sub_self]

theorem homD_chainD (W : RightAct k R T) (p : ℤ) (F : freeCochains P W S p) :
    (homD P U W p F).val = koszulSign k (p+1) • F.val.comp (chainD P U) := by
  apply free_ext
  intro s w q
  rw [homD_basis,LinearMap.smul_apply,LinearMap.comp_apply,chainD_word]

end HigherReconstruction.HHBarMap

