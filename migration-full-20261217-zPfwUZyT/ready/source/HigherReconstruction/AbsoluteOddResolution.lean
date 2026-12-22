import HigherReconstruction.AbsoluteLaurentExact

/-!
# An actual graded resolution: one exterior variable, one Laurent period

Let A=k[u,u⁻¹] ⊗ Λ(e), |u|=2, |e|=1, d=0.  Write u=u_R,
s=u_L/u_R, e=e_R, a=e_L-e_R.  Work by coordinates in every
integer degree j.  Pʲ consists of the following normal forms:

  u^((j-ε-α-h)/2) s^q e^ε a^α η^h p_n
  ε=(j-α-h) mod 2,  α,h ∈ {0,1},  q ∈ ℤ, n ∈ ℕ.

The four finite coefficient columns correspond to (α,h) = 00,10,01,11.
The free generators are p_n of degree 0 and η p_n of degree 1.  In
characteristic zero p_n is t^n/n!.  The divided basis needs no divisions.
  d p_n = a p_{n-1},  d(η p_n)=u(s−1)p_n + aη p_{n-1},
where p_{−1}=0.  In particular d is triangular in cell number 2n+h.
The operators below are actual maps; no equalities between coordinates
of different j are presumed except the specified u action.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture
open Finsupp
universe u
variable {k : Type u} [Field k]

abbrev P (k : Type u) [Zero k] := W k × W k × W k × W k

def shiftS : P k →ₗ[k] P k := S.prodMap (S.prodMap (S.prodMap S))

def shiftE (j : ℤ) : P k →ₗ[k] P k :=
  if j % 2 = 0 then LinearMap.id.prodMap ((0 : W k →ₗ[k] W k).prodMap
    ((0 : W k →ₗ[k] W k).prodMap LinearMap.id))
  else (0 : W k →ₗ[k] W k).prodMap (LinearMap.id.prodMap
    (LinearMap.id.prodMap (0 : W k →ₗ[k] W k)))

def shiftA₀ : P k →ₗ[k] P k where
  toFun x := (0,x.1,0,-x.2.2.1)
  map_add' x y := by simp [add_comm]
  map_smul' c x := by simp

def shiftA (j : ℤ) : P k →ₗ[k] P k := if j % 2 = 0 then shiftA₀ else -shiftA₀

def d₀ : P k →ₗ[k] P k where
  toFun x := (-B x.2.2.1, lower k x.1 - B x.2.2.2, 0, -lower k x.2.2.1)
  map_add' x y := by simp [add_comm, sub_add_sub_comm]
  map_smul' c x := by simp [smul_sub]

def d (j : ℤ) : P k →ₗ[k] P k := if j % 2 = 0 then d₀ else -d₀

theorem shiftS_apply (x : P k) :
    shiftS x = (S x.1, S x.2.1, S x.2.2.1, S x.2.2.2) := rfl

theorem shiftE_apply (j : ℤ) (x : P k) : shiftE j x =
    if j % 2 = 0 then (x.1,0,0,x.2.2.2) else (0,x.2.1,x.2.2.1,0) := by
  unfold shiftE; split <;> rfl

theorem shiftA₀_apply (x : P k) :
    shiftA₀ x = (0,x.1,0,-x.2.2.1) := rfl

theorem d₀_apply (x : P k) : d₀ x =
    (-B x.2.2.1, lower k x.1 - B x.2.2.2, 0, -lower k x.2.2.1) := rfl

theorem parity_next (j : ℤ) : (j+1) % 2 = 0 ↔ ¬ j % 2 = 0 := by omega
theorem parity_period (j : ℤ) : (j+2) % 2 = 0 ↔ j % 2 = 0 := by omega
@[simp] theorem B_S (x : W k) : B (S x) = S (B x) := by simp [B_eq]

theorem S_invertible : Function.Bijective (S (k := k)) := by
  let T : W k →ₗ[k] W k := Finsupp.mapRange.linearMap sInv
  have ts (x : W k) : T (S x) = x := Finsupp.ext fun n => sInv_sMul (x n)
  have st (x : W k) : S (T x) = x := Finsupp.ext fun n => sMul_sInv (x n)
  exact ⟨Function.LeftInverse.injective ts, fun x => ⟨T x,st x⟩⟩

theorem shiftS_invertible : Function.Bijective (shiftS (k := k)) := by
  constructor
  · intro x y h
    simp only [shiftS_apply, Prod.mk.injEq, S_invertible.1.eq_iff] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))
  · rintro ⟨a,b,c,d'⟩
    obtain ⟨x,rfl⟩ := S_invertible.2 a
    obtain ⟨y,rfl⟩ := S_invertible.2 b
    obtain ⟨z,rfl⟩ := S_invertible.2 c
    obtain ⟨w,rfl⟩ := S_invertible.2 d'
    exact ⟨(x,y,z,w), rfl⟩

@[simp] theorem shiftE_sq (j : ℤ) (x : P k) :
    shiftE (j+1) (shiftE j x) = 0 := by
  by_cases h : j % 2 = 0 <;> simp [shiftE_apply, parity_next, h]

@[simp] theorem shiftA_sq (j : ℤ) (x : P k) :
    shiftA (j+1) (shiftA j x) = 0 := by
  by_cases h : j % 2 = 0 <;> simp [shiftA, shiftA₀_apply, parity_next, h]

theorem shiftE_A (j : ℤ) (x : P k) :
    shiftE (j+1) (shiftA j x) = -shiftA (j+1) (shiftE j x) := by
  by_cases h : j % 2 = 0 <;>
    simp [shiftA, shiftA₀_apply, shiftE_apply, parity_next, h]

theorem shiftS_A (j : ℤ) (x : P k) : shiftS (shiftA j x) = shiftA j (shiftS x) := by
  by_cases h : j % 2 = 0 <;> simp [shiftS_apply, shiftA, shiftA₀_apply, h]

theorem shiftS_E (j : ℤ) (x : P k) : shiftS (shiftE j x) = shiftE j (shiftS x) := by
  by_cases h : j % 2 = 0 <;> simp [shiftS_apply, shiftE_apply, h]

theorem periodic_actions (j : ℤ) :
    shiftE (k := k) (j+2) = shiftE j ∧ shiftA (k := k) (j+2) = shiftA j ∧
      d (k := k) (j+2) = d j := by simp [shiftE, shiftA, d]

theorem d_E (j : ℤ) (x : P k) :
    d (j+1) (shiftE j x) = -shiftE (j+1) (d j x) := by
  by_cases h : j % 2 = 0 <;> simp [d, d₀_apply, shiftE_apply, parity_next, h]

theorem d_A (j : ℤ) (x : P k) :
    d (j+1) (shiftA j x) = -shiftA (j+1) (d j x) := by
  by_cases h : j % 2 = 0 <;> simp [d, d₀_apply, shiftA, shiftA₀_apply, parity_next, h]

theorem d_S (j : ℤ) (x : P k) : d j (shiftS x) = shiftS (d j x) := by
  by_cases h : j % 2 = 0 <;> simp [d, d₀_apply, shiftS_apply, h]

theorem d₀_sq (x : P k) : d₀ (d₀ x) = 0 := by simp [d₀_apply]

@[simp] theorem d_sq (j : ℤ) (x : P k) : d (j+1) (d j x) = 0 := by
  by_cases h : j % 2 = 0 <;> simp [d, d₀_sq, parity_next, h]

/-- Augment to Aʲ in the basis u^⌊j/2⌋ e^(j mod 2). -/
def aug : P k →ₗ[k] k := (Finsupp.lapply 0).comp (specialize.comp (LinearMap.fst _ _ _))

theorem aug_apply (x : P k) : aug x = specialize x.1 0 := rfl
@[simp] theorem aug_S (x : P k) : aug (shiftS x) = aug x := by
  simp [aug_apply, shiftS_apply]
@[simp] theorem aug_A (j : ℤ) (x : P k) : aug (shiftA j x) = 0 := by
  by_cases h : j%2 = 0 <;> simp [aug_apply, shiftA, shiftA₀_apply, h]
theorem aug_E (j : ℤ) (x : P k) : aug (shiftE j x) = if j%2 = 0 then aug x else 0 := by
  by_cases h : j%2 = 0 <;> simp [aug_apply, shiftE_apply, h]
@[simp] theorem aug_d (j : ℤ) (x : P k) : aug (d j x) = 0 := by
  by_cases h : j%2 = 0 <;> simp [aug_apply, d, d₀_apply, h]

theorem aug_surjective : Function.Surjective (aug (k := k)) := by
  intro z
  exact ⟨(include0 (single 0 z),0,0,0), by simp [aug_apply]⟩

/-- Simultaneously solve (s−1)z=A and lower z=D, including the n=0 coefficient. -/
theorem solve_corner (A D : W k) (hAD : lower k A = B D)
    (ha : specialize A 0 = 0) :
    ∃ z, B z = A ∧ lower k z = D := by
  obtain ⟨w, hw⟩ := (diffS_exact (A 0)).mp ha
  refine ⟨raise k D + single 0 w, ?_, by simp⟩
  rw [map_add, ← raise_B, ← hAD, B_single, hw, raise_lower]

theorem d₀_exact (x : P k) (hx : d₀ x = 0) (ha : aug x = 0) :
    ∃ y, d₀ y = x := by
  rcases x with ⟨p,q,r,t⟩
  have hr : B r = 0 := neg_eq_zero.mp (congrArg Prod.fst hx)
  have hpt : lower k p = B t := sub_eq_zero.mp (congrArg (fun w : P k => w.2.1) hx)
  obtain ⟨z,hz,hzt⟩ := solve_corner p t hpt ha
  have hzero : r = 0 := B_injective (hr.trans (map_zero B).symm)
  exact ⟨(raise k q,0,-z,0), by simp [d₀_apply,hz,hzt,hzero]⟩

theorem absolute_exact (j : ℤ) (x : P k) :
    d j x = 0 ∧ aug x = 0 ↔ ∃ y, d (j-1) y = x := by
  constructor
  · rintro ⟨hx,ha⟩
    have h₀ : d₀ x = 0 := by
      unfold d at hx
      split at hx <;> simpa using hx
    obtain ⟨y,hy⟩ := d₀_exact x h₀ ha
    unfold d
    split
    · exact ⟨y,hy⟩
    · exact ⟨-y,by simp [hy]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨by simpa using d_sq (j-1) y, aug_d _ _⟩

def cell (n : ℕ) : W k := single n (single 0 1)
def genP (n : ℕ) : P k := (cell n,0,0,0)
def genH (n : ℕ) : P k := (0,0,cell n,0)

theorem d_p_zero : d (k := k) 0 (genP 0) = 0 := by simp [d,d₀_apply,genP,cell]

theorem d_p (n : ℕ) : d (k := k) 0 (genP (n+1)) = shiftA 0 (genP n) := by
  simp [d, d₀_apply, genP, cell, shiftA,shiftA₀_apply]

theorem d_eta_zero : d (k := k) 1 (genH 0) = shiftS (genP 0) - genP 0 := by
  simp [d,d₀_apply,genP,genH,cell,shiftS_apply,B_eq]

theorem d_eta (n : ℕ) : d (k := k) 1 (genH (n+1)) =
    shiftS (genP (n+1)) - genP (n+1) + shiftA 1 (genH n) := by
  simp [d,d₀_apply,genP,genH,cell,shiftS_apply,shiftA,shiftA₀_apply,B_eq]

#print axioms shiftS_invertible
#print axioms d_E
#print axioms d_A
#print axioms d_S
#print axioms d_sq
#print axioms absolute_exact
#print axioms d_eta
end HigherReconstruction.AbsoluteFixture
