import HigherReconstruction.MoserJetSubstitution

/-!
# §7.1: faithfulness of generator coordinates

An augmented algebra endomorphism of the finite word algebra is
determined by its images of individual generators, and every choice of
augmentation-zero images occurs. This is a point-level assertion; no
affine group scheme or group smoothness is assumed.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

variable {k X : Type*} [Field k]

structure JetEndo (k X : Type*) [Field k] (n : ℕ) where
  run : WordJet k X n → WordJet k X n
  mul : ∀ P Q, run (jMul P Q) = jMul (run P) (run Q)
  add : ∀ P Q, run (jAdd P Q) = jAdd (run P) (run Q)
  smul : ∀ a P, run (jScale a P) = jScale a (run P)
  one : run (trunc n fUnit) = trunc n fUnit
  aug : ∀ (h : 1 ≤ n) P, rest h (run P) = rest h P

namespace JetEndo
variable {n : ℕ}

def ofAssign {A : X → WordJet k X n} (hA : JetAug A) : JetEndo k X n where
  run := subst A
  mul := subst_mul hA
  add := subst_add hA
  smul := subst_smul hA
  one := subst_one hA
  aug := subst_preserves_aug hA

def ident (k X : Type*) [Field k] (n : ℕ) : JetEndo k X n where
  run := id
  mul := fun _ _ => rfl
  add := fun _ _ => rfl
  smul := fun _ _ => rfl
  one := rfl
  aug := fun _ _ => rfl

def comp (F G : JetEndo k X n) : JetEndo k X n where
  run := F.run ∘ G.run
  mul := fun P Q => (congrArg F.run (G.mul P Q)).trans (F.mul _ _)
  add := fun P Q => (congrArg F.run (G.add P Q)).trans (F.add _ _)
  smul := fun a P => (congrArg F.run (G.smul a P)).trans (F.smul _ _)
  one := (congrArg F.run G.one).trans F.one
  aug := fun h P => (F.aug h (G.run P)).trans (G.aug h P)

def assign (F : JetEndo k X n) (x : X) : WordJet k X n := F.run (trunc n (letter k x))

theorem assign_aug (F : JetEndo k X n) : JetAug F.assign := by
  intro x
  change pad (F.assign x).val 0 = 0
  by_cases hz : 0 < n
  · rw [pad, dif_pos hz]
    have e := congrArg (fun J : WordJet k X 1 => J.val 0) (F.aug hz (trunc n (letter k x)))
    change (F.assign x).val ⟨0,hz⟩ = put 1 (word k [x]) 0 at e
    rw [e, put_at, if_neg (by decide)]
  · rw [pad, dif_neg hz]

/-- No extra compatibility of a map with an explicit word basis is
needed: multiplicativity and linearity already force it. -/
theorem generator_ext (F G : JetEndo k X n) (h : ∀ x, F.assign x = G.assign x) : F = G := by
  have e : F.run = G.run := by
    funext J
    obtain ⟨p,rfl⟩ := polyJet_surj n J
    induction p using word_ind with
    | one u =>
      induction u with
      | nil => rw [polyJet_one, F.one, G.one]
      | cons x u ih =>
        have z : word k (x::u) = cat k X (word k [x]) (word k u) := (cat_word [x] u).symm
        rw [z, polyJet_cat, F.mul, G.mul, polyJet_letter, ih]
        exact congrArg (fun z => jMul z (G.run (polyJet n (word k u)))) (h x)
    | zero =>
      have z : polyJet (k := k) (X := X) n 0 = jScale 0 (trunc n fUnit) := by
        rw [← polyJet_one, ← polyJet_smul, zero_smul]
      rw [z, F.smul, G.smul, F.one, G.one]
    | add p q hp hq => rw [polyJet_add, F.add, G.add, hp, hq]
    | smul a p hp => rw [polyJet_smul, F.smul, G.smul, hp]
  cases F
  cases G
  simp_all

theorem from_generators (F : JetEndo k X n) : ofAssign F.assign_aug = F :=
  generator_ext _ _ (fun x => subst_letter F.assign_aug x)

theorem ofAssign_comp {A B : X → WordJet k X n} (hA : JetAug A) (hB : JetAug B) :
    let C := fun x => subst A (B x)
    ∃ hC : JetAug C, ofAssign hC = (ofAssign hA).comp (ofAssign hB) := by
  let F := (ofAssign hA).comp (ofAssign hB)
  have e : F.assign = fun x => subst A (B x) := by
    funext x
    change subst A (subst B (trunc n (letter k x))) = subst A (B x)
    rw [subst_letter hB]
  have hC : JetAug (fun x => subst A (B x)) := e ▸ F.assign_aug
  exact ⟨hC, generator_ext _ F (fun x =>
    (subst_letter hC x).trans (congrFun e x).symm)⟩

def assignEquiv (k X : Type*) [Field k] (n : ℕ) :
    {A : X → WordJet k X n // JetAug A} ≃ JetEndo k X n where
  toFun A := ofAssign A.property
  invFun F := ⟨F.assign, F.assign_aug⟩
  left_inv A := Subtype.ext (funext fun x => subst_letter A.property x)
  right_inv F := F.from_generators

end JetEndo

abbrev JetAut (k X : Type*) [Field k] (n : ℕ) :=
  {F : JetEndo k X n // Function.Bijective F.run}

/-- A faithful parametrization on points. The remaining open-locus
theorem is to characterize bijectivity by the degree-one matrix. -/
def autAssignEquiv (k X : Type*) [Field k] (n : ℕ) :
    {A : X → WordJet k X n // JetAug A ∧ Function.Bijective (subst A)} ≃ JetAut k X n where
  toFun A := ⟨JetEndo.ofAssign A.property.1, A.property.2⟩
  invFun F := ⟨F.val.assign, F.val.assign_aug, by
    change Function.Bijective (JetEndo.ofAssign F.val.assign_aug).run
    rw [F.val.from_generators]
    exact F.property⟩
  left_inv A := Subtype.ext (funext fun x => subst_letter A.property.1 x)
  right_inv F := Subtype.ext F.val.from_generators

#print axioms JetEndo.generator_ext
#print axioms JetEndo.ofAssign_comp
#print axioms JetEndo.assignEquiv
#print axioms autAssignEquiv

end HigherReconstruction.Moser.InverseLimit

