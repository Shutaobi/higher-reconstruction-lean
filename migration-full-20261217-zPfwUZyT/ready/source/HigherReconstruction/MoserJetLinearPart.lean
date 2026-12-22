import HigherReconstruction.MoserJetTriangular

/-!
# Lifting the inverse of the degree-one part

The order-two cutoff (degrees 0 and 1) is an actual square-zero
algebra. Lift the inverse of that cutoff by zero-padding its generator
images, and correct the two compositions using triangular inversion.
Higher terms of the inverse are not postulated to be known.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

variable {k X : Type*} [Field k]

theorem JetAug.padded {m n : ℕ} {A : X → WordJet k X m} (hA : JetAug A) :
    JetAug (fun x => trunc n (padJet (A x))) := by
  intro x
  change pad (trunc n (padJet (A x))).val 0 = 0
  by_cases hz : 0 < n
  · rw [pad, dif_pos hz]
    exact hA x
  · rw [pad, dif_neg hz]

namespace JetEndo
variable {m n : ℕ}

/-- The inverse of a bijective jet homomorphism, preserving the same
augmentation and algebra operations. -/
def inverse (F : JetEndo k X n) (b : Function.Bijective F.run) : JetEndo k X n := by
  let e := Equiv.ofBijective F.run b
  have r (Q : WordJet k X n) : F.run (e.symm Q) = Q := e.apply_symm_apply Q
  refine ⟨e.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q
    apply b.injective
    rw [r, F.mul, r, r]
  · intro P Q
    apply b.injective
    rw [r, F.add, r, r]
  · intro a P
    apply b.injective
    rw [r, F.smul, r]
  · apply b.injective
    rw [r, F.one]
  · intro h P
    simpa only [r] using (F.aug h (e.symm P)).symm

theorem inverse_left (F : JetEndo k X n) (b : Function.Bijective F.run) (P : WordJet k X n) :
    (F.inverse b).run (F.run P) = P := (Equiv.ofBijective F.run b).symm_apply_apply P

theorem inverse_right (F : JetEndo k X n) (b : Function.Bijective F.run) (P : WordJet k X n) :
    F.run ((F.inverse b).run P) = P := (Equiv.ofBijective F.run b).apply_symm_apply P

def cut (F : JetEndo k X m) (h : n ≤ m) : JetEndo k X n :=
  ofAssign (F.assign_aug.restrict h)

theorem cut_natural (F : JetEndo k X m) (h : n ≤ m) (P : WordJet k X m) :
    rest h (F.run P) = (F.cut h).run (rest h P) := by
  have e : F.run P = subst F.assign P :=
    congrArg (fun G : JetEndo k X m => G.run P) F.from_generators.symm
  rw [e, subst_rest F.assign_aug]
  rfl

theorem cut_assign {A : X → WordJet k X m} (hA : JetAug A) (h : n ≤ m) :
    (ofAssign hA).cut h = ofAssign (hA.restrict h) := by
  have e : (ofAssign hA).assign = A := funext (subst_letter hA)
  apply generator_ext
  intro x
  change subst (fun y => rest h ((ofAssign hA).assign y)) (trunc n (letter k x)) =
    subst (fun y => rest h (A y)) (trunc n (letter k x))
  rw [e]

theorem bijective_cut (F : JetEndo k X m) (b : Function.Bijective F.run) (h : n ≤ m) :
    Function.Bijective (F.cut h).run := by
  let G := F.inverse b
  have l : Function.LeftInverse (G.cut h).run (F.cut h).run := by
    intro J
    obtain ⟨P,rfl⟩ := rest_surj h J
    rw [← F.cut_natural, ← G.cut_natural]
    exact congrArg (rest h) (F.inverse_left b P)
  have r : Function.RightInverse (G.cut h).run (F.cut h).run := by
    intro J
    obtain ⟨P,rfl⟩ := rest_surj h J
    rw [← G.cut_natural, ← F.cut_natural]
    exact congrArg (rest h) (F.inverse_right b P)
  exact ⟨l.injective, r.surjective⟩

/-- Necessity and sufficiency over any field. The cutoff here is
<2, i.e. constants together with the actual linear terms. -/
theorem bijective_iff_cut_two (F : JetEndo k X m) (h : 2 ≤ m) :
    Function.Bijective F.run ↔ Function.Bijective (F.cut h).run := by
  refine ⟨fun b => F.bijective_cut b h, ?_⟩
  intro b
  let U := F.cut h
  let V := U.inverse b
  let B : X → WordJet k X m := fun x => trunc m (padJet (V.assign x))
  have hB : JetAug B := V.assign_aug.padded
  let G := ofAssign hB
  have eB : (fun x => rest h (B x)) = V.assign := by
    funext x
    change rest h (trunc m (padJet (V.assign x))) = V.assign x
    rw [rest_trunc]
    exact trunc_pad (V.assign x)
  have eg (P : WordJet k X m) : rest h (G.run P) = V.run (rest h P) := by
    change rest h (subst B P) = V.run (rest h P)
    rw [subst_rest hB h, eB]
    exact congrArg (fun W : JetEndo k X 2 => W.run (rest h P)) V.from_generators
  have ef (P : WordJet k X m) : rest h (F.run P) = U.run (rest h P) := F.cut_natural h P
  have e₁ (x : X) : rest h ((F.comp G).assign x) = trunc 2 (letter k x) := by
    change rest h (F.run (G.run (trunc m (letter k x)))) = _
    rw [ef, eg, rest_trunc]
    exact U.inverse_right b _
  have e₂ (x : X) : rest h ((G.comp F).assign x) = trunc 2 (letter k x) := by
    change rest h (G.run (F.run (trunc m (letter k x)))) = _
    rw [eg, ef, rest_trunc]
    exact U.inverse_left b _
  have b₁ : Function.Bijective (F.comp G).run := by
    rw [← (F.comp G).from_generators]
    exact bijective_of_identity_linear (F.comp G).assign_aug h e₁
  have b₂ : Function.Bijective (G.comp F).run := by
    rw [← (G.comp F).from_generators]
    exact bijective_of_identity_linear (G.comp F).assign_aug h e₂
  refine ⟨fun P Q e => b₂.injective (congrArg G.run e), ?_⟩
  intro Q
  obtain ⟨P,e⟩ := b₁.surjective Q
  exact ⟨G.run P,e⟩

end JetEndo

theorem subst_bijective_iff_cut_two {n : ℕ} {A : X → WordJet k X n}
    (hA : JetAug A) (h : 2 ≤ n) :
    Function.Bijective (subst A) ↔ Function.Bijective (subst (fun x => rest h (A x))) := by
  have e := (JetEndo.ofAssign hA).bijective_iff_cut_two h
  rw [JetEndo.cut_assign hA h] at e
  exact e

#print axioms JetEndo.inverse
#print axioms JetEndo.cut_natural
#print axioms JetEndo.bijective_cut
#print axioms JetEndo.bijective_iff_cut_two
#print axioms subst_bijective_iff_cut_two

end HigherReconstruction.Moser.InverseLimit

