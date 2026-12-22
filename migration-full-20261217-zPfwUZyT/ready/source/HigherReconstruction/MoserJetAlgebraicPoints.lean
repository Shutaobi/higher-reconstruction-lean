import HigherReconstruction.MoserJetStabilizerClosed

/-! Paired coordinates of the actual finite jet automorphism group
are given by polynomial equations. Recover an augmented assignment
on every ambient array, then use the two inverse identities on letters. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Set MvPolynomial
open HigherReconstruction.Moser.AffineZariski
variable {k X : Type*} [Field k] [Fintype X] {n : ℕ}

def augWordLin (k X : Type*) [Field k] (n : ℕ) : JetVec k X n →ₗ[k] k := by
  by_cases h : 0 < n
  · let L : JetVec k X n →ₗ[k] Poly k X :=
      { toFun := fun p => p.val ⟨0,h⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact (Finsupp.lapply (R:=k) ([] : List X)).comp L
  · exact 0

omit [Fintype X] in
theorem augWord_eq (p : JetVec k X n) : augWordLin k X n p = (pad p.val 0) [] := by
  unfold augWordLin
  split <;> rename_i h
  · rw [pad, dif_pos h]
    rfl
  · rw [pad, dif_neg h]
    rfl

abbrev AugWord (k X : Type*) [Field k] (n : ℕ) := LinearMap.ker (augWordLin k X n)

omit [Fintype X] in
theorem augWord_iff_pad (p : JetVec k X n) :
    p ∈ LinearMap.ker (augWordLin k X n) ↔ pad p.val 0 = 0 := by
  rw [LinearMap.mem_ker, augWord_eq]
  constructor
  · intro h
    ext l
    cases l with
    | nil => exact h
    | cons x l =>
      have e : wt (fun _ : X => 1) (x::l) ≠ 0 := by rw [unitWeight]; simp
      rw [homogeneous_support (pad_good p 0) e]
      rfl
  · intro e
    rw [e]
    rfl

def augEncoder (k X : Type*) [Field k] (n : ℕ) : AugWord k X n →ₗ[k] (JetIndex X n → k) :=
  (coefficientMap n).comp (LinearMap.ker (augWordLin k X n)).subtype

omit [Fintype X] in
theorem augEncoder_inj : Function.Injective (augEncoder k X n) :=
  (coefficient_injective n).comp Subtype.val_injective

omit [Fintype X] in
theorem augInverse_exists (n : ℕ) :
    ∃ L : (JetIndex X n → k) →ₗ[k] AugWord k X n, L.comp (augEncoder k X n) = LinearMap.id := by
  have hker : LinearMap.ker (augEncoder k X n) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    apply (augEncoder_inj (k:=k) (X:=X) (n:=n))
    rw [map_zero]
    exact LinearMap.mem_ker.mp hx
  exact LinearMap.exists_leftInverse_of_injective (K:=k)
    (V:=↥(AugWord k X n)) (V':=JetIndex X n → k) (augEncoder k X n) hker

def augDecoder (k X : Type*) [Field k] (n : ℕ) :
    (JetIndex X n → k) →ₗ[k] AugWord k X n :=
  Classical.choose (augInverse_exists (k:=k) (X:=X) n)

omit [Fintype X] in
theorem decode_encode (p : AugWord k X n) : augDecoder k X n (augEncoder k X n p) = p :=
  LinearMap.congr_fun (Classical.choose_spec (augInverse_exists (k:=k) (X:=X) n)) p

def assignment (c : AutIndex X n → k) (x : X) : JetVec k X n :=
  (augDecoder k X n (fun i => c (x,i))).val

omit [Fintype X] in
theorem assignment_aug (c : AutIndex X n → k) : JetAug (assignment c) := by
  intro x
  exact (augWord_iff_pad _).mp (augDecoder k X n (fun i => c (x,i))).property

def coordinateEndo (c : AutIndex X n → k) : JetEndo k X n :=
  JetEndo.ofAssign (assignment_aug c)

omit [Fintype X] in
theorem coordinateEndo_assign (c : AutIndex X n → k) (x : X) :
    (coordinateEndo c).assign x = assignment c x :=
  subst_letter (assignment_aug c) x

omit [Fintype X] in
theorem decode_assignment (F : JetEndo k X n) (x : X) :
    assignment (fun i => coefficientMap n (F.assign i.1) i.2) x = F.assign x := by
  let a : AugWord k X n := ⟨F.assign x,(augWord_iff_pad _).mpr (F.assign_aug x)⟩
  exact congrArg Subtype.val (decode_encode a)

omit [Fintype X] in
theorem decode_endo (F : JetEndo k X n) :
    coordinateEndo (fun i => coefficientMap n (F.assign i.1) i.2) = F :=
  JetEndo.generator_ext _ _ (fun x => (coordinateEndo_assign _ x).trans (decode_assignment F x))

theorem assignment_expressed {c : A → I → k}
    (d : A → AutIndex X n → k)
    (hd : ∀ i, Expression c (fun a => d a i)) (x : X) :
    Expressed (coefficientMap n) c (fun a => assignment (d a) x) := by
  let L := (LinearMap.ker (augWordLin k X n)).subtype.comp (augDecoder k X n)
  exact linear_expression (P:=fun a i => d a (x,i)) (coord:=(LinearMap.id : (JetIndex X n → k) →ₗ[k] (JetIndex X n → k)))
    (fun _ _ h => h) (fun i => hd (x,i)) L (coefficientMap n)

#print axioms decode_endo
#print axioms assignment_expressed

end HigherReconstruction.Moser.InverseLimit
