import HigherReconstruction.PeifferGoodCutAdjoin
import HigherReconstruction.FixedPhi

/-! # The A=0 boundary case on the actual h-adjunction

A linear unital section of H⁰ cannot be chosen when Λ≠0 and H⁰=0.
The vanishing assertion is therefore not expressed by quantifying over
an empty type of choices. We give the contraction, a zero-coefficient
bimodule, and vanishing of the whole normalized HH³ group instead.
-/
noncomputable section
namespace HigherReconstruction
namespace GoodDGCut.Model
variable {k L : Type*} [Field k] [Ring L] [Algebra k L] (X : Model k L)

theorem contract {b : L} (hb : b ∈ X.gr.C (-1)) (db : X.gr.d b = 1)
    {n : ℤ} (x : L) (hx : x ∈ X.gr.C n) :
    b*x ∈ X.gr.C (n-1) ∧ X.gr.d (b*x) + b*X.gr.d x = x := by
  refine ⟨by rw [show n-1 = -1+n by omega]; exact X.mulC hb hx,?_⟩
  rw [X.leibniz hb,db,one_mul]
  change x + (-1 : k)^1 • (b*X.gr.d x) + b*X.gr.d x = x
  rw [pow_one,neg_one_smul,add_assoc,neg_add_cancel,add_zero]

theorem zero_cohomology {b : L} (hb : b ∈ X.gr.C (-1)) (db : X.gr.d b = 1)
    (n : ℤ) : Subsingleton (X.rawH n) := by
  have e : ∀ x : X.rawH n, x = 0 := by
    intro x
    obtain ⟨z,rfl⟩ := (X.win.Bd n).mkQ_surjective x
    refine (Submodule.Quotient.mk_eq_zero _).mpr ((X.bd_raw z).mpr ?_)
    obtain ⟨hm,he⟩ := X.contract hb db z.val z.property.1
    rw [X.rawZ_closed z,mul_zero,add_zero] at he
    exact ⟨_,hm,he⟩
  exact ⟨fun x y => (e x).trans (e y).symm⟩

end GoodDGCut.Model
namespace HAdjoin.Data
variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ] (W : Data k Λ)
  [Subsingleton W.words.fragment.H0]

theorem bridge :
    ∃ b : W.Q, b ∈ W.cutModel.gr.C (-1) ∧ W.cutModel.gr.d b = 1 := by
  have e : W.words.fragment.q 1 = 0 := Subsingleton.elim _ _
  obtain ⟨u,h⟩ := (W.words.fragment.q_zero _).mp e
  change W.words.d₁ u = 1 at h
  refine ⟨W.in1 u,W.mem_in1 u,?_⟩
  change W.d (W.in1 u) = 1
  rw [W.d_in1,h,map_one]

theorem acyclic (n : ℤ) : Subsingleton (W.cutModel.rawH n) := by
  obtain ⟨_,h,e⟩ := W.bridge
  exact W.cutModel.zero_cohomology h e n

theorem B_zero : Subsingleton W.words.fragment.Hminus := by
  haveI := W.acyclic (-1)
  exact W.hMinusInWords.symm.injective.subsingleton

theorem no_section [Nontrivial Λ] : ¬Nonempty W.words.fragment.extension.Choice := by
  rintro ⟨s⟩
  have h : (1 : W.words.fragment.H0) = 0 := Subsingleton.elim _ _
  exact one_ne_zero (s.unital.symm.trans ((congrArg s.σ h).trans (map_zero _)))

def zeroActions : FixedPhi.Actions k k W.words.fragment.H0 W.words.fragment.Hminus := by
  haveI := W.B_zero
  exact {
    L := 0
    R := 0
    L_one := fun _ => Subsingleton.elim _ _
    R_one := fun _ => Subsingleton.elim _ _
    L_mul := fun _ _ _ => Subsingleton.elim _ _
    R_mul := fun _ _ _ => Subsingleton.elim _ _
    LR := fun _ _ _ => Subsingleton.elim _ _
    L_c := fun _ _ _ => Subsingleton.elim _ _
    R_c := fun _ _ _ => Subsingleton.elim _ _ }

theorem no_class (a : FixedPhi.Actions k k W.words.fragment.H0 W.words.fragment.Hminus) :
    Subsingleton a.HH3 := by
  haveI := W.B_zero
  have hs : Subsingleton a.cycles := ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
  exact a.boundaries.mkQ_surjective.subsingleton

theorem kappa_zero (t : W.zeroActions.cycles) : W.zeroActions.kappa t = 0 := by
  haveI := W.no_class W.zeroActions
  exact Subsingleton.elim _ _

#print axioms acyclic
#print axioms B_zero
#print axioms no_section
#print axioms kappa_zero
end HAdjoin.Data
end HigherReconstruction

