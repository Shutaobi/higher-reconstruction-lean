import HigherReconstruction.CoefficientVanishing

/-!
# The one-stage obstruction and the inverse equations in the tail

Sources: Lemma 4.5, lines 1795–1847, and Theorem 4.3, lines 1998–2017.
This module proves the bar cancellation, existence of solutions in a
specified coordinate chart, the cocycle translation bijection, and the
inverse equations on unary maps. The chart itself, including the signed
projection from coderivations and the change-of-defect formula, is NOT
constructed here. These remain manuscript obligations.
-/

namespace HigherReconstruction.Spine.Later

open Coefficients

/-- The bar complex of a fixed truncation, retaining the underlying
additive carrier and differential. -/
structure BarObject where
  T : Type*
  [addT : AddCommGroup T]
  b : T →+ T
  square : ∀ x, b (b x) = 0

attribute [instance] BarObject.addT

def defect (X Y : BarObject) (F : X.T →+ Y.T) : X.T →+ Y.T :=
  Y.b.comp F - F.comp X.b

/-- The sign in the second term is positive. -/
theorem bianchi (X Y : BarObject) (F : X.T →+ Y.T) :
    Y.b.comp (defect X Y F) + (defect X Y F).comp X.b = 0 := by
  apply AddMonoidHom.ext
  intro x
  change Y.b (Y.b (F x) - F (X.b x)) + (Y.b (F (X.b x)) - F (X.b (X.b x))) = 0
  rw [map_sub, Y.square, X.square, map_zero, zero_sub, sub_zero, neg_add_cancel]

/-- S is the p=n+2 cochain slice with target-layer coefficients.
The candidates must be the coalgebra maps over the *given* truncation,
parameterized by their normalized Taylor coefficients c in degree −n.
The fields refer to the projected error, not to existence of a solution. -/
structure Bar (S : Slice) (X Y : BarObject) where
  candidate : S.C → (X.T →+ Y.T)
  read : (X.T →+ Y.T) →+ S.D
  symbol : (X.T →+ Y.T) →+ S.E
  coderivation : (X.T →+ Y.T) → Prop
  initial : coderivation (defect X Y (candidate 0))
  differential : ∀ w, coderivation w →
    S.next (read w) = symbol (Y.b.comp w + w.comp X.b)
  variation : ∀ c, read (defect X Y (candidate c)) =
    read (defect X Y (candidate 0)) + S.d c
  detects : ∀ c, read (defect X Y (candidate c)) = 0 → defect X Y (candidate c) = 0

namespace Bar

variable {S : Slice} {X Y : BarObject} (B : Bar S X Y)

def obstruction : S.D := B.read (defect X Y (B.candidate 0))

theorem closed : S.next B.obstruction = 0 := by
  unfold obstruction
  rw [B.differential _ B.initial, bianchi, map_zero]

/-- Solutions commute with the *whole* bar differential. -/
def Solves (c : S.C) : Prop :=
  ∀ x, Y.b (B.candidate c x) = B.candidate c (X.b x)

abbrev Solutions := {c : S.C // B.Solves c}

theorem solves_iff (c : S.C) : B.Solves c ↔ B.obstruction + S.d c = 0 := by
  unfold obstruction
  rw [← B.variation]
  constructor
  · intro h
    have e : defect X Y (B.candidate c) = 0 :=
      AddMonoidHom.ext fun x => sub_eq_zero.mpr (h x)
    rw [e, map_zero]
  · intro h x
    exact sub_eq_zero.mp (congrArg (fun g : X.T →+ Y.T => g x) (B.detects c h))

theorem solvable (vanish : S.Exact) : Nonempty B.Solutions := by
  obtain ⟨a, ha⟩ := vanish _ B.closed
  exact ⟨⟨-a, (B.solves_iff _).mpr (by rw [map_neg, ha, add_neg_cancel])⟩⟩

theorem difference (a c : B.Solutions) : S.d (c.val - a.val) = 0 := by
  have h : B.obstruction + S.d c.val = B.obstruction + S.d a.val :=
    ((B.solves_iff _).mp c.property).trans ((B.solves_iff _).mp a.property).symm
  rw [map_sub, add_left_cancel h, sub_self]

/-- It is the cocycles, not cohomology classes, acting on the solutions. -/
def translations (a : B.Solutions) : S.d.ker ≃ B.Solutions where
  toFun z := ⟨a.val + z.val, (B.solves_iff _).mpr (by
    rw [map_add, AddMonoidHom.mem_ker.mp z.property, add_zero]
    exact (B.solves_iff _).mp a.property)⟩
  invFun c := ⟨c.val - a.val, AddMonoidHom.mem_ker.mpr (B.difference a c)⟩
  left_inv z := Subtype.ext (add_sub_cancel_left a.val z.val)
  right_inv c := Subtype.ext (add_sub_cancel a.val c.val)

end Bar

/-- The adjacent slice, sharing its middle and upper terms with S.
There is no separate assumption identifying a formal difference
with some unrelated cohomology group. -/
structure Previous (S : Slice) where
  L : Type*
  [addL : AddCommGroup L]
  d : L →+ S.C
  square : ∀ x, S.d (d x) = 0

attribute [instance] Previous.addL

def Previous.slice {S : Slice} (P : Previous S) : Slice where
  C := P.L
  D := S.C
  E := S.D
  d := P.d
  next := S.d
  square := P.square

/-- The self-comparison chart is over the identity truncation.
Only the raw formulas for composition and the identity are supplied:
commutation and the resulting inverse equation are proved below. -/
structure Composite {S T : Slice} {X Y : BarObject} {M N : Type*} [AddCommGroup M]
    (n : ℕ) (F : Bar S X Y) (G : Bar T Y X)
    (u : S.C → M → N) (v : T.C → N → M) where
  U : Slice
  self : Bar U X X
  prev : Previous U
  unit : U.C
  unit_eq : ∀ x, self.candidate unit x = x
  comp : S.C → T.C → U.C
  comp_eq : ∀ c d x, self.candidate (comp c d) x = G.candidate d (F.candidate c x)
  eval : U.C → M → M
  unary_difference : ∀ c d x, eval (comp c d - unit) x = v d (u c x) - x
  PriorLayer : Type*
  [addPrior : AddCommGroup PriorLayer]
  m₁ : M →+ PriorLayer
  minimal : ∀ x, m₁ x = 0
  signed : prev.L → (PriorLayer →+ M)
  primitive : 0 < n → ∀ h x, eval (prev.d h) x = signed h (m₁ x)

section Composite

variable {S T : Slice} {X Y : BarObject} {M N : Type*} [AddCommGroup M]
    {n : ℕ} {F : Bar S X Y} {G : Bar T Y X} {u : S.C → M → N} {v : T.C → N → M}

theorem Composite.inverse (B : Composite n F G u v) (positive : 0 < n)
    (vanish : B.prev.slice.Exact) (c : F.Solutions) (d : G.Solutions) :
    ∀ x, v d.val (u c.val x) = x := by
  let one : B.self.Solutions := ⟨B.unit, fun x => by rw [B.unit_eq, B.unit_eq]⟩
  let gf : B.self.Solutions := ⟨B.comp c.val d.val, fun x => by
    rw [B.comp_eq, B.comp_eq, d.property, c.property]⟩
  have h : B.U.d (B.comp c.val d.val - B.unit) = 0 := B.self.difference one gf
  obtain ⟨a, ha⟩ := vanish _ h
  change B.prev.d a = B.comp c.val d.val - B.unit at ha
  letI := B.addPrior
  intro x
  apply sub_eq_zero.mp
  rw [← B.unary_difference, ← ha, B.primitive positive, B.minimal, map_zero]

end Composite


/-- The simple pairs and their extension bound must be consistent
between the two successive degrees at which the proof is applied. -/
structure ExtBound (d : ℕ) where
  Simple : Type*
  ext : ℕ → Simple → Simple → Type*
  above : ∀ p, d < p → ∀ i j, Subsingleton (ext p i j)

abbrev ExtBound.pairs {d : ℕ} (E : ExtBound d) (p : ℕ) :=
  fun ij : E.Simple × E.Simple => E.ext p ij.1 ij.2

theorem ExtBound.vanish {d p : ℕ} {S : Slice} (E : ExtBound d) (h : d < p)
    (A : Complete (E.pairs p) S) : S.Exact :=
  A.vanish (fun i => E.above p h i.1 i.2)

/-- Structural data for the stage at depth n over f. The two model
comparisons in opposite directions must be in the same bar objects.
The four complete coefficient systems, unlike four supplied HH
vanishings, are inputs for Lemma 4.4. -/
structure LaterData (d n : ℕ) {Current Next : Type*} (drop : Next → Current)
    (f : Current) where
  X : BarObject
  Y : BarObject
  S : Slice
  T : Slice
  E₁ : ExtBound d
  E₂ : ExtBound d
  F : Bar S X Y
  G : Bar T Y X
  forwardCoeffs : Complete (E₁.pairs (n + 2)) S
  backwardCoeffs : Complete (E₂.pairs (n + 2)) T
  M : Type*
  N : Type*
  [addM : AddCommGroup M]
  [addN : AddCommGroup N]
  unary : S.C → M → N
  revUnary : T.C → N → M
  gf : Composite n F G unary revUnary
  fg : Composite n G F revUnary unary
  sourceCoeffs : Complete (E₁.pairs (n + 1)) gf.prev.slice
  targetCoeffs : Complete (E₂.pairs (n + 1)) fg.prev.slice
  barInverse : ∀ c : F.Solutions, Function.Bijective (unary c.val) → ∃ y, drop y = f

attribute [instance] LaterData.addM LaterData.addN

section LaterData

variable {d n : ℕ} {Current Next : Type*} {drop : Next → Current} {f : Current}

/-- Discharge both unary inverse equations and existence of the
underlying candidates in Spine.LaterLift from the four charts.
The bound n ≥ d, rather than n ≥ d−1, matters in the last two uses. -/
noncomputable def LaterData.toLaterLift (A : LaterData d n drop f)
    (hd : 2 ≤ d) (hn : d ≤ n) : LaterLift drop f :=
  let c := Classical.choice (A.F.solvable (A.E₁.vanish (p := n + 2)
    (by omega) A.forwardCoeffs))
  let e := Classical.choice (A.G.solvable (A.E₂.vanish (p := n + 2)
    (by omega) A.backwardCoeffs))
  { M := A.M
    M' := A.N
    u := A.unary c.val
    v := A.revUnary e.val
    gf := A.gf.inverse (by omega) (A.E₁.vanish (p := n + 1)
      (by omega) A.sourceCoeffs) c e
    fg := A.fg.inverse (by omega) (A.E₂.vanish (p := n + 1)
      (by omega) A.targetCoeffs) e c
    barInverse := A.barInverse c }

/-- A constructor with exactly the index convention of Postnikov.later.
For r=d−2 the first new depth is (r+1)+1=d. -/
noncomputable def automatic_tail {P : ℕ → Type*} (r : ℕ)
    (drop : ∀ i, P (i + 1) → P i)
    (data : ∀ j (p : P (r + 1 + j)),
      LaterData (r + 2) (r + 1 + j + 1) (drop (r + 1 + j)) p) :
    ∀ j (p : P (r + 1 + j)), LaterLift (drop (r + 1 + j)) p :=
  fun j p => (data j p).toLaterLift (by omega) (by omega)

end LaterData

#print axioms bianchi
#print axioms Bar.closed
#print axioms Bar.solves_iff
#print axioms Bar.solvable
#print axioms Bar.difference
#print axioms Bar.translations
#print axioms Composite.inverse
#print axioms ExtBound.vanish
#print axioms LaterData.toLaterLift
#print axioms automatic_tail

end HigherReconstruction.Spine.Later

