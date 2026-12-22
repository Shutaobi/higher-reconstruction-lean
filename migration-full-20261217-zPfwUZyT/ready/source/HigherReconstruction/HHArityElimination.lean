import HigherReconstruction.HHArityCone

/-!
# Eq. (4.2) without spectral sequence convergence assumptions

Arity projections, sections supported in arities at least n and a finite,
degree-dependent separating bound are the only filtration data. The differential
and pullback need only preserve the decreasing filtration. The graded maps are
constructed, not supplied; the cone is filtered by the maximum of the two
bounds in its *different* degrees. The residual is corrected from low to high.
-/
namespace HigherReconstruction.HHArityCone
open Spine.Coefficients
noncomputable section
universe u v w

structure Axis (A : Type u) [AddCommGroup A] where
  G : ℕ → Type u
  [add : ∀ n, AddCommGroup (G n)]
  cut : ∀ n, A →+ G n
  put : ∀ n, G n →+ A
  retract : ∀ n z, cut n (put n z) = z
  lower : ∀ n z i, i < n → cut i (put n z) = 0
  bound : ℕ
  separate : ∀ x, (∀ i, i ≤ bound → cut i x = 0) → x = 0

attribute [instance] Axis.add

namespace Axis
variable {A : Type u} {B : Type v} {C : Type w}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (P : Axis A) (Q : Axis B) (L : Axis C)

def Fil (n : ℕ) (x : A) : Prop := ∀ i, i < n → P.cut i x = 0

theorem zero (n : ℕ) : P.Fil n 0 := fun _ _ => map_zero _

theorem put_fil (n : ℕ) (x : P.G n) : P.Fil n (P.put n x) :=
  P.lower n x

theorem zero_of_fil (x : A) (h : P.Fil (P.bound + 1) x) : x = 0 :=
  P.separate x (fun i hi => h i (Nat.lt_succ_of_le hi))

variable {P Q L} {n : ℕ}

theorem Fil.weaken {x : A} (h : P.Fil n x) {i : ℕ} (hi : i ≤ n) :
    P.Fil i x := fun j hj => h j (lt_of_lt_of_le hj hi)

theorem Fil.sub {x y : A} (hx : P.Fil n x) (hy : P.Fil n y) :
    P.Fil n (x-y) := by
  intro i hi
  rw [map_sub, hx i hi, hy i hi, sub_zero]

theorem Fil.add {x y : A} (hx : P.Fil n x) (hy : P.Fil n y) :
    P.Fil n (x+y) := by
  intro i hi
  rw [map_add, hx i hi, hy i hi, add_zero]

theorem Fil.neg {x : A} (hx : P.Fil n x) : P.Fil n (-x) := by
  intro i hi
  rw [map_neg, hx i hi, neg_zero]

theorem Fil.advance {x : A} (h : P.Fil n x) (hx : P.cut n x = 0) :
    P.Fil (n+1) x := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
  · exact h i hi
  · exact hx

theorem Fil.residue {x : A} (h : P.Fil n x) :
    P.Fil (n+1) (x - P.put n (P.cut n x)) := by
  apply (h.sub (P.put_fil n _)).advance
  rw [map_sub, P.retract, sub_self]

variable (P Q)

def Preserves (f : A →+ B) : Prop := ∀ n x, P.Fil n x → Q.Fil n (f x)

def gr (f : A →+ B) (n : ℕ) : P.G n →+ Q.G n :=
  (Q.cut n).comp (f.comp (P.put n))

variable {P Q} {f : A →+ B}

/-- The lower arities of x have to be zero. This is not true on *all* x. -/
theorem Preserves.leading (hf : P.Preserves Q f) {x : A} (hx : P.Fil n x) :
    P.gr Q f n (P.cut n x) = Q.cut n (f x) := by
  have h := hf (n+1) _ hx.residue n (Nat.lt_succ_self n)
  rw [map_sub, map_sub, sub_eq_zero] at h
  exact h.symm

variable (P Q)
def pair : Axis (A × B) where
  G n := P.G n × Q.G n
  cut n := (P.cut n).prodMap (Q.cut n)
  put n := (P.put n).prodMap (Q.put n)
  retract n z := Prod.ext (P.retract n z.1) (Q.retract n z.2)
  lower n z i hi := Prod.ext (P.lower n z.1 i hi) (Q.lower n z.2 i hi)
  bound := max P.bound Q.bound
  separate _ h := Prod.ext
    (P.separate _ (fun i hi => congrArg Prod.fst (h i (le_max_of_le_left hi))))
    (Q.separate _ (fun i hi => congrArg Prod.snd (h i (le_max_of_le_right hi))))

theorem pair_fil (x : A × B) :
    (P.pair Q).Fil n x ↔ P.Fil n x.1 ∧ Q.Fil n x.2 := by
  constructor
  · intro h
    exact ⟨fun i hi => congrArg Prod.fst (h i hi), fun i hi => congrArg Prod.snd (h i hi)⟩
  · rintro ⟨h, h'⟩ i hi
    exact Prod.ext (h i hi) (h' i hi)

end Axis

namespace System

structure Arity (X : System) where
  atDeg : ∀ p, Axis (X.V p)
  filtered : ∀ p, (atDeg p).Preserves (atDeg (p+1)) (X.d p)

namespace Arity
variable {X : System.{u}} {Y : System.{v}} (P : X.Arity) (Q : Y.Arity)

/-- Restrict to an arity, apply the actual differential, project back.
The resulting differential squares to zero by filteredness and X.sq. -/
def gr (n : ℕ) : System where
  V p := (P.atDeg p).G n
  d p := (P.atDeg p).gr (P.atDeg (p+1)) (X.d p) n
  sq p x := by
    have h := P.filtered p n _ ((P.atDeg p).put_fil n x)
    exact ((P.filtered (p+1)).leading h).trans (by rw [X.sq, map_zero])

/-- Eliminate arities < n. At step m the *current residual* is a cycle;
subtraction of a lifted graded primitive cannot spoil earlier arities. -/
theorem eliminate (p : ℤ) (start : ℕ) (z : X.V (p+1)) (hz : X.d (p+1) z = 0)
    (hs : (P.atDeg (p+1)).Fil start z)
    (exactGr : ∀ i, start ≤ i → i ≤ (P.atDeg (p+1)).bound →
      ((P.gr i).slice p).Exact) (n : ℕ) (hn : n ≤ (P.atDeg (p+1)).bound+1) :
    ∃ h, (P.atDeg p).Fil start h ∧ (P.atDeg (p+1)).Fil n (z - X.d p h) := by
  induction n with
  | zero => exact ⟨0, (P.atDeg p).zero _, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ m ih =>
    by_cases hsm : start ≤ m
    · obtain ⟨h, hf, hr⟩ := ih (Nat.le_of_succ_le hn)
      have hc : X.d (p+1) (z - X.d p h) = 0 := by rw [map_sub, hz, X.sq, sub_zero]
      have hg : (P.gr m).d (p+1) ((P.atDeg (p+1)).cut m (z-X.d p h)) = 0 :=
        ((P.filtered (p+1)).leading hr).trans (by rw [hc, map_zero])
      obtain ⟨u, hu⟩ := exactGr m hsm (Nat.le_of_succ_le_succ hn) _ hg
      have hf' := (P.atDeg p).put_fil m u
      refine ⟨h + (P.atDeg p).put m u, hf.add (hf'.weaken hsm), ?_⟩
      rw [map_add, ← sub_sub]
      apply (hr.sub (P.filtered p m _ hf')).advance
      rw [map_sub, sub_eq_zero]
      exact hu.symm
    · refine ⟨0, (P.atDeg p).zero _, ?_⟩
      rw [map_zero, sub_zero]
      exact hs.weaken (Nat.lt_of_not_ge hsm)

/-- A genuine filtered primitive, after finitely many steps in this degree. -/
theorem filtered_primitive (p : ℤ) (start : ℕ) (z : X.V (p+1)) (hz : X.d (p+1) z = 0)
    (hs : (P.atDeg (p+1)).Fil start z)
    (exactGr : ∀ i, start ≤ i → i ≤ (P.atDeg (p+1)).bound →
      ((P.gr i).slice p).Exact) :
    ∃ h, (P.atDeg p).Fil start h ∧ X.d p h = z := by
  obtain ⟨h, hf, hr⟩ := P.eliminate p start z hz hs exactGr _ le_rfl
  exact ⟨h, hf, (sub_eq_zero.mp ((P.atDeg (p+1)).zero_of_fil _ hr)).symm⟩

theorem exact (p : ℤ)
    (exactGr : ∀ i, i ≤ (P.atDeg (p+1)).bound → ((P.gr i).slice p).Exact) :
    (X.slice p).Exact := by
  intro z hz
  obtain ⟨w, _, hw⟩ := P.filtered_primitive p 0 z hz
    (fun _ hi => (Nat.not_lt_zero _ hi).elim) (fun i _ => exactGr i)
  exact ⟨w, hw⟩

def Preserves (F : X.Hom Y) : Prop :=
  ∀ p, (P.atDeg p).Preserves (Q.atDeg p) (F.app p)

namespace Preserves
variable {P Q} {F : X.Hom Y} (hf : P.Preserves Q F)

include hf in
theorem comm (n : ℕ) (p : ℤ) (x : (P.gr n).V p) :
    (P.atDeg (p+1)).gr (Q.atDeg (p+1)) (F.app (p+1)) n ((P.gr n).d p x) =
    (Q.gr n).d p ((P.atDeg p).gr (Q.atDeg p) (F.app p) n x) := by
  have hx := (P.atDeg p).put_fil n x
  exact ((hf (p+1)).leading (P.filtered p n _ hx)).trans
    ((congrArg ((Q.atDeg (p+1)).cut n) (F.comm p _)).trans
      ((Q.filtered p).leading (hf p n _ hx)).symm)

def grMap (n : ℕ) : (P.gr n).Hom (Q.gr n) where
  app p := (P.atDeg p).gr (Q.atDeg p) (F.app p) n
  comm := hf.comm n

def coneArity : F.cone.Arity where
  atDeg p := (Q.atDeg p).pair (P.atDeg (p+1))
  filtered p n z hz := by
    obtain ⟨hy, hx⟩ := (Axis.pair_fil _ _ _).mp hz
    apply (Axis.pair_fil _ _ _).mpr
    exact ⟨(Q.filtered p n _ hy).add (hf (p+1) n _ hx), (P.filtered (p+1) n _ hx).neg⟩

include hf in
theorem cone_bound (p : ℤ) : (hf.coneArity.atDeg p).bound =
    max (Q.atDeg p).bound (P.atDeg (p+1)).bound := rfl

/-- This checks both the off-diagonal sign and the shift, not just a type
equivalence between the two underlying graded objects. -/
theorem gr_cone_d (n : ℕ) (p : ℤ) (z : ((hf.grMap n).cone).V p) :
    (hf.coneArity.gr n).d p z = (hf.grMap n).cone.d p z := by
  change ((Q.atDeg (p+1)).cut n (_ + _), (P.atDeg ((p+1)+1)).cut n (-_)) = _
  rw [map_add, map_neg]
  rfl

/-- Transport exactness using the preceding comparison of actual differentials. -/
theorem exact_cone (p : ℤ)
    (diagonal : ∀ n, n ≤ max (Q.atDeg (p+1)).bound (P.atDeg ((p+1)+1)).bound →
      Function.Surjective ((hf.grMap n).onH p) ∧
      Function.Injective ((hf.grMap n).onH (p+1))) :
    (F.cone.slice p).Exact := by
  apply hf.coneArity.exact
  intro n hn z hz
  obtain ⟨sur, inj⟩ := diagonal n hn
  have hdz : (hf.grMap n).cone.d (p+1) z = 0 :=
    (hf.gr_cone_d n (p+1) z).symm.trans hz
  obtain ⟨a, ha⟩ := (hf.grMap n).cone_exact p sur inj z hdz
  exact ⟨a, (hf.gr_cone_d n p a).trans ha⟩

/-- Two adjacent cone slices, with their *own* bounds. -/
theorem bijective (p : ℤ)
    (diagonal : ∀ q, q = p-1 ∨ q = p → ∀ n,
      n ≤ max (Q.atDeg (q+1)).bound (P.atDeg ((q+1)+1)).bound →
      Function.Surjective ((hf.grMap n).onH q) ∧
      Function.Injective ((hf.grMap n).onH (q+1))) :
    Function.Bijective (F.onH p) :=
  F.bijective_of_two_cones p
    (hf.exact_cone (p-1) (diagonal _ (.inl rfl)))
    (hf.exact_cone p (diagonal _ (.inr rfl)))

def comparison (p : ℤ)
    (diagonal : ∀ q, q = p-1 ∨ q = p → ∀ n,
      n ≤ max (Q.atDeg (q+1)).bound (P.atDeg ((q+1)+1)).bound →
      Function.Surjective ((hf.grMap n).onH q) ∧
      Function.Injective ((hf.grMap n).onH (q+1))) :
    X.H p ≃+ Y.H p := AddEquiv.ofBijective (F.onH p) (hf.bijective p diagonal)

/-- Use the external bar-resolution identification *only on the Q side*.
The map from Y to Ext is the inverse of the induced pullback, then barExt. -/
def toExt (p : ℤ)
    (diagonal : ∀ q, q = p-1 ∨ q = p → ∀ n,
      n ≤ max (Q.atDeg (q+1)).bound (P.atDeg ((q+1)+1)).bound →
      Function.Surjective ((hf.grMap n).onH q) ∧
      Function.Injective ((hf.grMap n).onH (q+1)))
    {E : Type*} (barExt : X.H p ≃ E) : Y.H p ≃ E :=
  (hf.comparison p diagonal).symm.toEquiv.trans barExt

include hf in
theorem simple (p : ℤ)
    (diagonal : ∀ q, q = p-1 ∨ q = p → ∀ n,
      n ≤ max (Q.atDeg (q+1)).bound (P.atDeg ((q+1)+1)).bound →
      Function.Surjective ((hf.grMap n).onH q) ∧
      Function.Injective ((hf.grMap n).onH (q+1)))
    {I : Type*} {Ext : I → Type*} (i : I) (barExt : X.H p ≃ Ext i) :
    FiniteFactors Ext (Y.slice p) :=
  .simple i (hf.toExt p diagonal barExt)

end Preserves
end Arity
end System
end
end HigherReconstruction.HHArityCone
