import HigherReconstruction.PeifferNodeCech

/-! # The sections are exactly the even and odd polynomial parts
For a common monomial s^l u^n t^i in the first trivialization of O(j)
multiply by a^j: the original exponents are (l,2n+j−i,i). This gives
an actual k-linear equivalence on all sections, not just a counting
argument. Intertwining with multiplication by degree-zero monomials
is recorded on the same indexing equivalence.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable (k : Type u) [Field k]

def original (j : ℤ) (p : Weight) : Poly :=
  (p.1,(2*(p.2.1:ℤ)+j-p.2.2).toNat,p.2.2.toNat)

def chart (j : ℤ) (a : Poly) : Weight :=
  (a.1,(((a.2.1:ℤ)+a.2.2-j)/2).toNat,a.2.2)

theorem on_both {j : ℤ} {p : Weight} (h : p ∈ left ∩ right j) :
    original j p ∈ eligible j := by
  change 0 ≤ p.2.2 ∧ p.2.2 ≤ 2*(p.2.1:ℤ)+j at h
  refine ⟨p.2.1,?_⟩
  simp only [original]
  omega

theorem to_both {j : ℤ} {p : Poly} (h : p ∈ eligible j) :
    chart j p ∈ left ∩ right j := by
  obtain ⟨n,e⟩ := h
  simp only [chart,left,right,Set.mem_inter_iff,Set.mem_setOf_eq]
  omega

def identify (j : ℤ) : ↥(left ∩ right j) ≃ ↥(eligible j) where
  toFun p := ⟨original j p.val,on_both p.property⟩
  invFun a := ⟨chart j a.val,to_both a.property⟩
  left_inv p := by
    apply Subtype.ext
    have h : 0 ≤ p.val.2.2 ∧ p.val.2.2 ≤ 2*(p.val.2.1:ℤ)+j := p.property
    change chart j (original j p.val) = p.val
    refine Prod.ext ?_ ?_ <;> first | rfl | skip
    apply Prod.ext <;> simp only [chart,original] <;> omega
  right_inv a := by
    obtain ⟨n,h⟩ := a.property
    apply Subtype.ext
    change original j (chart j a.val) = a.val
    refine Prod.ext ?_ ?_ <;> first | rfl | skip
    apply Prod.ext <;> simp only [chart,original] <;> omega

theorem monomial {j : ℤ} {p q : Weight} (hp : p ∈ left ∩ right 0)
    (hq : q ∈ left ∩ right j) : original j (p+q) = original 0 p + original j q := by
  change 0 ≤ p.2.2 ∧ p.2.2 ≤ 2*(p.2.1:ℤ)+0 at hp
  change 0 ≤ q.2.2 ∧ q.2.2 ≤ 2*(q.2.1:ℤ)+j at hq
  refine Prod.ext ?_ ?_ <;> first | rfl | skip
  apply Prod.ext <;> simp only [original,Prod.snd_add,Prod.fst_add] <;> omega

def sections (j : ℤ) : H0 k j ≃ₗ[k] Finsupp.supported k k (eligible j) :=
  (LinearEquiv.ofBijective _ (bij k j)).symm.trans (Finsupp.congr _ _ (identify j))

def parity (i : ℕ) : Set Poly := {p | (p.2.1+p.2.2) % 2 = i}

def even : H0 k 0 ≃ₗ[k] Finsupp.supported k k (parity 0) := by
  have h : eligible 0=parity 0 := by
    ext p
    constructor
    · rintro ⟨n,h⟩
      change (p.2.1+p.2.2)%2=0
      omega
    · intro e
      change (p.2.1+p.2.2)%2=0 at e
      exact ⟨(p.2.1+p.2.2)/2,by omega⟩
  exact (sections k 0).trans (LinearEquiv.ofEq _ _ (congrArg (Finsupp.supported k k) h))

def odd : H0 k 1 ≃ₗ[k] Finsupp.supported k k (parity 1) := by
  have h : eligible 1=parity 1 := by
    ext p
    constructor
    · rintro ⟨n,h⟩
      change (p.2.1+p.2.2)%2=1
      omega
    · intro e
      change (p.2.1+p.2.2)%2=1 at e
      exact ⟨(p.2.1+p.2.2)/2,by omega⟩
  exact (sections k 1).trans (LinearEquiv.ofEq _ _ (congrArg (Finsupp.supported k k) h))

theorem ext_vanish : Subsingleton (H1 k (-1)) ∧ Subsingleton (H1 k 0) ∧
    Subsingleton (H1 k 1) := ⟨first k _ le_rfl,first k _ (by decide),first k _ (by decide)⟩

#print axioms sections
#print axioms even
#print axioms odd
#print axioms ext_vanish
end HigherReconstruction.ResidueDual.Node.Cech
