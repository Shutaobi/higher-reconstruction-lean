import HigherReconstruction.PeifferJetMatrix

/-! # Finitely many scalar tests for all weighted contact transformations -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

namespace Frame
variable {ι : Type} [Fintype ι] (b : Module.Basis ι k A)


theorem by_pairs (T : A →ₗ[k] A)
    (h : ∀ i j, T (b i * b j) * T 1 = T (b i) * T (b j)) : Shape T := by
  intro x y
  have left (i : ι) : T (b i * y) * T 1 = T (b i) * T y := by
    rw [← b.sum_repr y]
    simp only [Finset.mul_sum,Finset.sum_mul,map_sum,mul_smul_comm,
      map_smul,smul_mul_assoc,h]
  rw [← b.sum_repr x]
  simp only [Finset.sum_mul,map_sum,smul_mul_assoc,map_smul,left]

omit [Fintype ι] in
theorem by_basis (T U : A →ₗ[k] A) (h : ∀ i, T (U (b i)) = b i) :
    T.comp U = LinearMap.id :=
  b.ext (fun i => h i)

def Valid (z : Coord ι → k) (f t : A) : Prop :=
  (∀ (p : Bool) i, decode b z (!p) (decode b z p (b i)) = b i) ∧
  (∀ p i j, decode b z p (b i * b j) * decode b z p 1 =
    decode b z p (b i) * decode b z p (b j)) ∧ decode b z false f = t

theorem valid_iff (z : Coord ι → k) (f t : A) :
    Valid b z f t ↔ ∃ g : group k A, g.val f = t ∧ code b g = z := by
  constructor
  · rintro ⟨hi,hs,ht⟩
    let g : group k A :=
      ⟨LinearEquiv.ofLinear (decode b z false) (decode b z true)
        (by_basis b _ _ (hi true)) (by_basis b _ _ (hi false)),
          by_pairs b _ (hs false), by_pairs b _ (hs true)⟩
    refine ⟨g,ht,?_⟩
    funext i
    rcases i with ⟨p,i,j⟩
    cases p
    · exact decode_rep b z false _ _
    · exact decode_rep b z true _ _
  · rintro ⟨g,rfl,rfl⟩
    unfold Valid
    simp only [decode_code]
    refine ⟨?_,?_,rfl⟩
    · intro p i
      cases p
      · exact g.val.symm_apply_apply _
      · exact g.val.apply_symm_apply _
    · intro p i j
      cases p
      · exact g.property.1 _ _
      · exact g.property.2 _ _

#print axioms valid_iff
end Frame
end HigherReconstruction.ContactDescent

