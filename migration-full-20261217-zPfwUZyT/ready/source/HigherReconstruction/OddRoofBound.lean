import HigherReconstruction.OddRoofNorm

/-! A uniform estimate on every summand of every simultaneous brace.
The label weight ω can be any integral linear combination of internal
degree, exterior order, and the constant function (arity). It need not
be the grading g used in the Koszul signs. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
variable {k A B C : Type*} [Field k]
set_option maxHeartbeats 450000

variable {g : A → ℤ} {u : A} {p q : ℤ}
  {f b h : Co k A} {hs : List (Op k A)}

variable {ω : A → ℤ} {r s t : ℤ} {costs : List ℤ}

def Lower (ω : A → ℤ) (r : ℤ) (f : Co k A) : Prop :=
  ∀ w, ∀ z ∈ (f w).support, r ≤ ω z - degree ω w

theorem Lower.add (hf : Lower ω r f) (hh : Lower ω r h) : Lower ω r (f+h) := by
  classical
  intro w z hz
  rcases Finset.mem_union.mp (Finsupp.support_add hz) with e|e
  · exact hf w z e
  · exact hh w z e

theorem Lower.smul (hf : Lower ω r f) (a : k) : Lower ω r (a • f) :=
  fun w z hz => hf w z (Finsupp.support_smul hz)

theorem Lower.sub (hf : Lower ω r f) (hh : Lower ω r h) : Lower ω r (f-h) := by
  simpa only [neg_smul,one_smul,sub_eq_add_neg] using hf.add (hh.smul (-1:k))

theorem Lower.weaken (hf : Lower ω r f) (h : s ≤ r) : Lower ω s f :=
  fun w z hz => h.trans (hf w z hz)

def lower (k : Type*) [Field k] (ω : A → ℤ) (r : ℤ) : Submodule k (Co k A) where
  carrier := {f | Lower ω r f}
  zero_mem' := by intro w z h; simp at h
  add_mem' := fun hf hh => Lower.add hf hh
  smul_mem' := fun a _ h => Lower.smul h a

theorem sum_origin {L : List A} {F : A → Letters k B} {z : B}
    (hz : z ∈ (L.map F).sum.support) : ∃ a ∈ L, z ∈ (F a).support := by
  classical
  induction L with
  | nil => simp at hz
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons] at hz
    rcases Finset.mem_union.mp (Finsupp.support_add hz) with h|h
    · exact ⟨a,List.mem_cons_self,h⟩
    obtain ⟨a',e,j⟩ := ih h
    exact ⟨a',List.mem_cons_of_mem _ e,j⟩

theorem linear_origin {x : Letters k A} {F : A → Letters k B} {z : B}
    (hz : z ∈ (Finsupp.linearCombination k F x).support) :
    ∃ a ∈ x.support, z ∈ (F a).support := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp hz
  rw [Finsupp.linearCombination_apply,Finsupp.sum_apply,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro a ha
  have h : F a z = 0 := by
    by_contra e
    exact hn ⟨a,ha,Finsupp.mem_support_iff.mpr e⟩
  rw [Finsupp.smul_apply,h,smul_zero]

theorem Lower.front (hf : Lower ω r f) (l : List A) (a : A) :
    Lower ω (r + degree ω l + ω a) (fun w => f (l ++ a :: w)) := by
  intro w z hz
  have e := hf _ _ hz
  rw [degree_append,show degree ω (a::w) = ω a + degree ω w by rfl] at e
  omega

theorem Lower.inserts (hf : Lower ω r f)
    (hh : List.Forall₂ (fun x : Op k A => fun y => Lower ω y x.2) hs costs) (d : ℤ) :
    Lower ω (r+costs.sum) (aux g hs d f) := by
  induction hh generalizing f r d with
  | nil => simpa only [List.sum_nil,add_zero,aux] using hf
  | @cons op c hs cs h hs' ih =>
    obtain ⟨q,b⟩ := op
    intro w z hz
    simp only [aux] at hz
    obtain ⟨⟨l,m,t⟩,hcut,e⟩ := sum_origin hz
    obtain ⟨a,ha,hz'⟩ := linear_origin (Finsupp.support_smul e)
    have L := ih (hf.front l a) (d+degree g l+degree g m) t z hz'
    have M := h m a ha
    rw [← cuts_eq hcut,degree_append,degree_append,List.sum_cons]
    omega

theorem Lower.braces (hf : Lower ω r f)
    (hh : List.Forall₂ (fun x : Op k A => fun y => Lower ω y x.2) hs costs) :
    Lower ω (r+costs.sum) (brace g f hs) := hf.inserts hh 0

theorem Lower.unary (hf : Lower ω r f) (hh : Lower ω s h) :
    Lower ω (r+s) (brace g f [(q,h)]) := by
  simpa only [List.sum_cons,List.sum_nil,add_zero] using
    hf.braces (g:=g) (hs:=[(q,h)]) (costs:=[s]) (.cons hh .nil)

theorem Lower.brackets (hf : Lower ω r f) (hh : Lower ω s h) :
    Lower ω (r+s) (bracket g p q f h) := by
  have B : Lower ω (r+s) (brace g h [(p,f)]) := by rw [add_comm]; exact hh.unary hf
  exact (hf.unary hh).sub (B.smul _)

theorem Lower.cups (hb : Lower ω t b) (hf : Lower ω r f) (hh : Lower ω s h) :
    Lower ω (t+(r+s)) (cup g b p q f h) := by
  unfold cup
  apply Lower.smul
  simpa only [List.sum_cons,List.sum_nil,add_zero] using
    hb.braces (g:=g) (hs:=[(p,f),(q,h)]) (costs:=[r,s]) (.cons hf (.cons hh .nil))

#print axioms linear_origin
#print axioms Lower.braces
#print axioms Lower.brackets
#print axioms Lower.cups
end HigherReconstruction.OddRoof.Taylor
