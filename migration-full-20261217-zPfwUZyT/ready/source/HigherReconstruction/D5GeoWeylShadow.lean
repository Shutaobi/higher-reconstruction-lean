import HigherReconstruction.D5GeoBaseChange

/-!
# D₅: the permutation shadow of a diagonal sign change

On five coordinates every involution has a fixed point. An
involution commuting with all of its permutation conjugates is
therefore the identity. This small observation will replace the
irreducibility and diagram-automorphism arguments in the text.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

abbrev Index := Fin 5
abbrev Vec (K : Type*) := Index → K
abbrev GL (K : Type*) [Field K] := Vec K ≃ₗ[K] Vec K
variable {K : Type*} [Field K]

theorem involution_fixed (p : Equiv.Perm Index) (h : ∀ i, p (p i) = i) :
    ∃ i, p i = i := by
  by_contra! hn
  let f := fun i : Index => if i < p i then (1 : ℕ) else 0
  have hpair (i : Index) : f i + f (p i) = 1 := by
    simp only [f,h]
    rcases lt_or_gt_of_ne (hn i) with e|e
    · rw [if_neg (not_lt_of_ge e.le),if_pos e]
    · rw [if_pos e,if_neg (not_lt_of_ge e.le)]
  have sum : (∑ i, f i) + (∑ i, f i) = 5 := by
    calc
      _ = (∑ i, f i) + (∑ i, f (p i)) := by rw [Equiv.sum_comp p]
      _ = _ := by rw [← Finset.sum_add_distrib];simp [hpair,Index]
  omega

def conjugate (q p : Equiv.Perm Index) : Equiv.Perm Index :=
  (q.symm.trans p).trans q

theorem shadow_id (p : Equiv.Perm Index) (h : ∀ i, p (p i) = i)
    (comm : ∀ (q : Equiv.Perm Index) i, p (conjugate q p i) = conjugate q p (p i)) :
    ∀ i, p i = i := by
  obtain ⟨j,hj⟩ := involution_fixed p h
  intro i
  by_contra hi
  have e : i ≠ j := fun he => hi (he.symm ▸ hj)
  have e' : p i ≠ j := fun he => e (p.injective (he.trans hj.symm))
  have hc := comm (Equiv.swap i j) i
  change p (Equiv.swap i j (p (Equiv.swap i j i))) =
    Equiv.swap i j (p (Equiv.swap i j (p i))) at hc
  rw [Equiv.swap_apply_left,hj,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hi e',h,Equiv.swap_apply_left] at hc
  exact e' hc

def basis (i : Index) : Vec K := fun j => if j = i then 1 else 0

@[simp] theorem basis_eq (i : Index) : (basis i : Vec K) i = 1 := if_pos rfl

theorem basis_ne (i : Index) : (basis i : Vec K) ≠ 0 := by
  intro h
  have e := congrFun h i
  exact one_ne_zero ((basis_eq i).symm.trans e)

theorem scaled_unique {i j : Index} {u v : K} (h : u ≠ 0)
    (e : u • (basis i : Vec K) = v • (basis j : Vec K)) : i = j := by
  by_contra hn
  have ee := congrFun e i
  simp [basis,hn,h] at ee

def Shadow (F : GL K) (p : Equiv.Perm Index) : Prop :=
  ∀ i : Index, ∃ a : K, a ≠ 0 ∧ F (basis i) = a • basis (p i)

def WeylMap (F : GL K) : Prop :=
  ∃ (p : Equiv.Perm Index) (ε : Vec K), (∀ i, ε i ^ 2 = 1) ∧ (∏ i, ε i) = 1 ∧
    ∀ i, F (basis i) = ε i • basis (p i)

def conj (L F : GL K) : GL K := (L.symm.trans F).trans L

def Normalizes (L : GL K) : Prop :=
  (∀ F, WeylMap F → WeylMap (conj L F)) ∧ (∀ F, WeylMap F → WeylMap (conj L.symm F))

theorem sign_ne {s : K} (h : s^2 = 1) : s ≠ 0 := by
  intro e
  rw [e,zero_pow (by decide : 2 ≠ 0)] at h
  exact zero_ne_one h

theorem WeylMap.shadow {F : GL K} (h : WeylMap F) :
    ∃ p : Equiv.Perm Index, Shadow F p := by
  obtain ⟨p,ε,hε,_,e⟩ := h
  exact ⟨p,fun i => ⟨ε i,sign_ne (hε i),e i⟩⟩

theorem Shadow.involution {F : GL K} {p : Equiv.Perm Index} (s : Shadow F p)
    (h : ∀ x, F (F x) = x) (i : Index) : p (p i) = i := by
  obtain ⟨a,ha,ea⟩ := s i
  obtain ⟨b,hb,eb⟩ := s (p i)
  have e := h (basis i)
  rw [ea,map_smul,eb,smul_smul] at e
  exact scaled_unique (mul_ne_zero ha hb) (e.trans (one_smul K _).symm)

theorem Shadow.commute {F G : GL K} {p q : Equiv.Perm Index} (s : Shadow F p)
    (t : Shadow G q) (h : ∀ x, F (G x) = G (F x)) (i : Index) :
    p (q i) = q (p i) := by
  obtain ⟨a,ha,ea⟩ := s i
  obtain ⟨b,hb,eb⟩ := t i
  obtain ⟨c,hc,ec⟩ := s (q i)
  obtain ⟨d,_,ed⟩ := t (p i)
  have e := h (basis i)
  rw [ea,eb,map_smul,map_smul,ec,ed,smul_smul,smul_smul] at e
  exact scaled_unique (mul_ne_zero hb hc) e

def perm (q : Equiv.Perm Index) : GL K where
  toFun v i := v (q.symm i)
  invFun v i := v (q i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem perm_basis (q : Equiv.Perm Index) (i : Index) :
    perm q (basis i : Vec K) = basis (q i) := by
  funext j
  change (if q.symm j = i then (1:K) else 0) = if j = q i then 1 else 0
  simp only [Equiv.symm_apply_eq]

theorem perm_weyl (q : Equiv.Perm Index) : WeylMap (perm q (K:=K)) :=
  ⟨q,1,by simp,by simp,fun i => by rw [perm_basis,Pi.one_apply,one_smul]⟩

theorem Shadow.conjugate_perm {F : GL K} {p : Equiv.Perm Index} (s : Shadow F p)
    (q : Equiv.Perm Index) : Shadow (conj (perm q) F) (conjugate q p) := by
  intro i
  obtain ⟨a,ha,e⟩ := s (q.symm i)
  refine ⟨a,ha,?_⟩
  change perm q (F (perm q.symm (basis i))) = a • basis (q (p (q.symm i)))
  rw [perm_basis,e,map_smul,perm_basis]

end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
