import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Conditional reconstruction spine, 15 December manuscript

The witnesses called "Supported", "Full", "Periodic", etc. are *types of
comparisons supplied by a caller*, not definitions of dg categories or
equivalences. No field declares the conclusion of the main theorem. See
ASSUMPTIONS.md for each boundary, including what the numbered statements
require before these arguments can be applied.

The two inverse-limit arguments below have intentionally different inputs:
closed transporter images need only stabilize (§3.3 / Cor. 7.1), whereas
after the critical layer one has a lift of every chosen isomorphism (§4.4).
-/

namespace HigherReconstruction.Spine

/-! ## Compatible choices. Indices in the jet case are shifted down by one. -/

/-- A chosen zeroth term must be preserved, not merely replaced by an arbitrary one. -/
theorem compatible_chain {T : ℕ → Type*} (drop : ∀ n, T (n + 1) → T n)
    (step : ∀ n (x : T n), ∃ y, drop n y = x) (start : T 0) :
    ∃ a : ∀ n, T n, a 0 = start ∧ ∀ n, drop n (a (n + 1)) = a n := by
  let a : ∀ n, T n := Nat.rec (motive := T) start
    (fun n x => Classical.choose (step n x))
  exact ⟨a, rfl, fun n => Classical.choose_spec (step n (a n))⟩

section Jets

variable {T : ℕ → Type*} (proj : ∀ m n, n ≤ m → T m → T n)

/-- The point belongs to the image from every higher order. -/
def Continues (n : ℕ) (x : T n) : Prop :=
  ∀ m (hnm : n ≤ m), ∃ y, proj m n hnm y = x

/-- The geometric input to Lemma 3.2: eventual constancy of the images,
not surjectivity of all transition maps. -/
def StableImages : Prop :=
  ∀ n, ∃ r, ∃ hnr : n ≤ r, ∀ m (hrm : r ≤ m),
    Set.range (proj m n (hnr.trans hrm)) = Set.range (proj r n hnr)

variable (compose : ∀ m r n (hrm : r ≤ m) (hnr : n ≤ r) (x : T m),
    proj r n hnr (proj m r hrm x) = proj m n (hnr.trans hrm) x)
include compose

/-- Projecting an arbitrary high-order point beyond stabilization gives
a point in *all* images at the specified lower order. -/
theorem eventual_point {n r : ℕ} (hnr : n ≤ r)
    (stable : ∀ m (hrm : r ≤ m),
      Set.range (proj m n (hnr.trans hrm)) = Set.range (proj r n hnr))
    (y : T r) : Continues proj n (proj r n hnr y) := by
  intro m hnm
  rcases le_total r m with hrm | hmr
  · have h : proj r n hnr y ∈ Set.range (proj m n (hnr.trans hrm)) := by
      rw [stable m hrm]
      exact ⟨y, rfl⟩
    exact h
  · exact ⟨proj r m hmr y, compose r m n hmr hnm y⟩

/-- Lemma 3.2, also used by Corollary 7.1. Closedness and noetherianity
supply the stabilization hypothesis outside this theorem. -/
theorem compatible_jets (points : ∀ n, Nonempty (T n)) (stable : StableImages proj) :
    ∃ a : ∀ n, T n, ∀ n, proj (n + 1) n (Nat.le_succ n) (a (n + 1)) = a n := by
  let S := fun n => {x : T n // Continues proj n x}
  let d : ∀ n, S (n + 1) → S n := fun n z =>
    ⟨proj (n + 1) n (Nat.le_succ n) z.val, by
      intro m hnm
      by_cases hm : n + 1 ≤ m
      · obtain ⟨y, hy⟩ := z.property m hm
        exact ⟨y, by rw [← hy, compose]⟩
      · have he : m = n := by omega
        subst m
        exact ⟨proj (n + 1) n (Nat.le_succ n) z.val,
          compose (n + 1) n n (Nat.le_succ n) (le_refl n) z.val⟩⟩
  have step : ∀ n (x : S n), ∃ y, d n y = x := by
    intro n x
    obtain ⟨r, hr, hs⟩ := stable (n + 1)
    obtain ⟨y, hy⟩ := x.property r ((Nat.le_succ n).trans hr)
    refine ⟨⟨_, eventual_point proj compose hr hs y⟩, Subtype.ext ?_⟩
    exact (compose r (n + 1) n hr (Nat.le_succ n) y).trans hy
  obtain ⟨r, hr, hs⟩ := stable 0
  obtain ⟨y⟩ := points r
  obtain ⟨a, _, ha⟩ := compatible_chain d step ⟨_, eventual_point proj compose hr hs y⟩
  exact ⟨fun n => (a n).val, fun n => congrArg Subtype.val (ha n)⟩

end Jets

/-- Both descent and right equivalence need additional mathematical
input: construction of the jet transporters, their eventual stable
images, and an interpretation of a compatible family. -/
structure JetData (Result : Type*) where
  T : ℕ → Type*
  proj : ∀ m n, n ≤ m → T m → T n
  compose : ∀ m r n (hrm : r ≤ m) (hnr : n ≤ r) (x : T m),
    proj r n hnr (proj m r hrm x) = proj m n (hnr.trans hrm) x
  points : ∀ n, Nonempty (T n)
  stable : StableImages proj
  interpret : ∀ a : ∀ n, T n,
    (∀ n, proj (n + 1) n (Nat.le_succ n) (a (n + 1)) = a n) → Nonempty Result

theorem JetData.finish {Result : Type*} (j : JetData Result) : Nonempty Result := by
  obtain ⟨a, ha⟩ := compatible_jets j.proj j.compose j.points j.stable
  exact j.interpret a ha

/-! ## Theorem 2.1: residual count, parity, and minimal stabilization. -/

/-- The split form Σ yᵢwᵢ + εt² + h(x₁,…,xₗ).
The count includes variables absent from h. -/
structure Split where
  pairs : ℕ
  epsilon : ℕ
  bit : epsilon ≤ 1
  residual : ℕ
  positive : 0 < 2 * pairs + epsilon + residual

def Split.rank (s : Split) : ℕ := 2 * s.pairs + s.epsilon

def Split.dim (s : Split) : ℕ := s.rank + s.residual - 1

theorem Split.parity (s : Split) : s.rank % 2 = s.epsilon := by
  have := s.bit
  unfold rank
  omega

/-- At most one side changes. Equal resulting dimensions automatically
choose the smaller side; this excludes spurious common stabilization. -/
def Minimal (s t : Split) (a b : ℕ) : Prop :=
  (a = 0 ∨ b = 0) ∧ s.dim + 2 * a = t.dim + 2 * b

theorem align_pairs (s t : Split) (vars : s.residual = t.residual)
    (parity : s.rank % 2 = t.rank % 2) :
    ∃ a b, Minimal s t a b ∧ s.rank + 2 * a = t.rank + 2 * b := by
  rw [s.parity, t.parity] at parity
  refine ⟨t.pairs - s.pairs, s.pairs - t.pairs, ?_⟩
  have hs := s.positive
  have ht := t.positive
  unfold Minimal Split.dim Split.rank
  omega

theorem Minimal.left_lower {s t : Split} {a b : ℕ} (h : Minimal s t a b) :
    0 < a ↔ s.dim < t.dim := by
  unfold Minimal at h
  omega

theorem Minimal.unique {s t : Split} {a b c d : ℕ}
    (h : Minimal s t a b) (h' : Minimal s t c d) : a = c ∧ b = d := by
  unfold Minimal at *
  omega

/-- Applies both to the full dg singularity category (2.1) and the
possibly smaller thick(M) (4.2). No equivalence is modelled merely as
a bijection of objects. The last field is the dg restriction principle. -/
structure SupportCut (Ambient Supported : Type*) where
  Left : Type*
  Right : Type*
  supported₁ : Left → Prop
  supported₂ : Right → Prop
  finiteEnd₁ : Left → Prop
  finiteEnd₂ : Right → Prop
  characterize₁ : ∀ x, supported₁ x ↔ finiteEnd₁ x
  characterize₂ : ∀ y, supported₂ y ↔ finiteEnd₂ y
  action : Ambient → Left → Right
  preserve : ∀ e x, finiteEnd₁ x ↔ finiteEnd₂ (action e x)
  restrict : ∀ e, (∀ x, supported₁ x ↔ supported₂ (action e x)) → Nonempty Supported

theorem SupportCut.cut {Ambient Supported : Type*} (C : SupportCut Ambient Supported)
    (e : Ambient) : Nonempty Supported :=
  C.restrict e fun x => (C.characterize₁ x).trans
    ((C.preserve e x).trans (C.characterize₂ (C.action e x)).symm)

section Classification

variable (k : Type*) [Field k] (R₁ R₂ : ℕ → Type*)
  [∀ n, CommRing (R₁ n)] [∀ n, CommRing (R₂ n)]
  [∀ n, Algebra k (R₁ n)] [∀ n, Algebra k (R₂ n)]

/-- Rᵢ n is the base obtained by adding n hyperbolic pairs. -/
def StableIso (s t : Split) : Prop :=
  ∃ a b, Minimal s t a b ∧ Nonempty (R₁ a ≃ₐ[k] R₂ b)

/-- Geometric obligations for Theorem 2.1. The complex corner and the
ground-field descent are explicitly separate. The jet argument above
addresses only the inverse-system component of descent. -/
structure Classification (s t : Split) (Supported Full : Type*) where
  ComplexSupport : Type*
  ComplexCorner : Type*
  ComplexContact : Type*
  Contact : Type*
  reduce : Supported → Nonempty ComplexSupport
  primitive : ComplexSupport → Nonempty ComplexCorner
  recover : ComplexCorner → s.residual = t.residual ∧
    s.rank % 2 = t.rank % 2 ∧ Nonempty ComplexContact
  contactJets : ComplexContact → JetData Contact
  matchForms : ∀ a b, s.residual = t.residual → s.rank + 2 * a = t.rank + 2 * b →
    Contact → Nonempty (R₁ a ≃ₐ[k] R₂ b)
  periodic : ∀ a b, (R₁ a ≃ₐ[k] R₂ b) → Nonempty Full
  cut : SupportCut Full Supported

variable {k R₁ R₂} {s t : Split} {Supported Full : Type*}

/-- The three adjacent equivalences of the four conditions in Theorem 2.1.
No assumption identifying the two category-witness types is used. -/
theorem theorem_2_1 (C : Classification k R₁ R₂ s t Supported Full) :
    let residual := s.residual = t.residual ∧ s.rank % 2 = t.rank % 2 ∧ Nonempty C.Contact
    (Nonempty Supported ↔ residual) ∧
      (residual ↔ StableIso k R₁ R₂ s t) ∧
      (StableIso k R₁ R₂ s t ↔ Nonempty Full) := by
  intro residual
  have h₁ : Nonempty Supported → residual := by
    rintro ⟨e⟩
    obtain ⟨c⟩ := C.reduce e
    obtain ⟨p⟩ := C.primitive c
    obtain ⟨hl, hp, ⟨u⟩⟩ := C.recover p
    exact ⟨hl, hp, (C.contactJets u).finish⟩
  have h₂ : residual → StableIso k R₁ R₂ s t := by
    rintro ⟨hl, hp, ⟨u⟩⟩
    obtain ⟨a, b, hmin, hr⟩ := align_pairs s t hl hp
    exact ⟨a, b, hmin, C.matchForms a b hl hr u⟩
  have h₃ : StableIso k R₁ R₂ s t → Nonempty Full := by
    rintro ⟨a, b, _, ⟨e⟩⟩
    exact C.periodic a b e
  have h₄ : Nonempty Full → Nonempty Supported := by
    rintro ⟨e⟩
    exact C.cut.cut e
  exact ⟨⟨h₁, fun h => h₄ (h₃ (h₂ h))⟩,
         ⟨h₂, fun h => h₁ (h₄ (h₃ h))⟩, ⟨h₃, fun h => h₂ (h₁ (h₄ h))⟩⟩

theorem fixed_dimension (C : Classification k R₁ R₂ s t Supported Full)
    (dim : s.dim = t.dim) (supported : Nonempty Supported) : Nonempty (R₁ 0 ≃ₐ[k] R₂ 0) := by
  obtain ⟨h₁, h₂, _⟩ := theorem_2_1 C
  obtain ⟨a, b, hmin, iso⟩ := h₂.mp (h₁.mp supported)
  have hz : Minimal s t 0 0 := ⟨Or.inl rfl, by rw [dim]⟩
  obtain ⟨rfl, rfl⟩ := hmin.unique hz
  exact iso

/-- Proposition 4.2 only needs the finite-End cut inside thick(M).
The stronger NCCR generation witness is not a field here. -/
structure QuotientRoute (Zigzag Supported : Type*) where
  MoritaQ : Type*
  Periodic : Type*
  forget : Zigzag → Nonempty MoritaQ
  periodic : MoritaQ → Nonempty Periodic
  cut : SupportCut Periodic Supported

theorem proposition_4_2 {Zigzag : Type*}
    (C : Classification k R₁ R₂ s t Supported Full)
    (D : QuotientRoute Zigzag Supported) (dim : s.dim = t.dim)
    (e : D.MoritaQ) : Nonempty (R₁ 0 ≃ₐ[k] R₂ 0) := by
  obtain ⟨p⟩ := D.periodic e
  exact fixed_dimension C dim (D.cut.cut p)

end Classification


/-! ## The critical layer of Theorem 4.3 -/

/-- Dimensions in (4.3) after setting n = d−1. The two short exact
sequences are explicit rank inputs; (4.4) is derived from them. -/
structure Layer (S : Type*) where
  ext : S → S → ℕ
  hh : S → S → ℕ
  imageRank : S → S → ℕ
  multiplicity : S → S → ℕ
  hhNext : S → S → ℕ
  leftExact : ∀ x y, hh x y + imageRank x y = ext x y
  rightExact : ∀ x y, imageRank x y + hhNext x y = multiplicity x y

/-- The additive form of (4.4) avoids truncated subtraction on ℕ. -/
theorem multiplicity_4_4 {S : Type*} (L : Layer S) (x y : S) :
    L.multiplicity x y + L.hh x y = L.ext x y + L.hhNext x y := by
  have := L.leftExact x y
  have := L.rightExact x y
  omega

def Matches {S T : Type*} (e : S ≃ T) (a : S → S → ℕ) (b : T → T → ℕ) : Prop :=
  ∀ x y, a x y = b (e x) (e y)

/-- In coordinates I' ⊕ C' and I ⊕ C, transport identifies both
complements with HH^{d+1}(P,V). Naturality of the boundary gives
the equality on second coordinates. No invertibility on I' is assumed. -/
structure Block (k : Type*) [Field k] (u v q : ℕ) where
  t : ((Fin u → k) × (Fin q → k)) →ₗ[k] ((Fin v → k) × (Fin q → k))
  quotient : ∀ x, (t x).2 = x.2

/-- The replacement is a *linear equivalence*, keeps t on a complement
and changes it only by a map with image in the first summand. -/
def Block.Repaired {k : Type*} [Field k] {u v q : ℕ} (b : Block k u v q) : Prop :=
  ∃ e : ((Fin u → k) × (Fin q → k)) ≃ₗ[k] ((Fin v → k) × (Fin q → k)),
    (∀ x, (e x - b.t x).2 = 0) ∧ ∀ z, e (0, z) = b.t (0, z)

theorem Block.repair {k : Type*} [Field k] {u v q : ℕ}
    (b : Block k u v q) (ranks : u = v) : b.Repaired := by
  subst v
  let f : (Fin q → k) →ₗ[k] (Fin u → k) :=
    (LinearMap.fst k _ _).comp (b.t.comp (LinearMap.inr k _ _))
  let e : ((Fin u → k) × (Fin q → k)) ≃ₗ[k] ((Fin u → k) × (Fin q → k)) :=
    { toFun := fun x => (x.1 + f x.2, x.2)
      invFun := fun y => (y.1 - f y.2, y.2)
      left_inv := by intro x; simp
      right_inv := by intro y; simp
      map_add' := by intro x y; simp [add_add_add_comm]
      map_smul' := by intro a x; simp [smul_add] }
  refine ⟨e, fun x => ?_, fun z => ?_⟩
  · change x.2 - (b.t x).2 = 0
    rw [b.quotient, sub_self]
  · apply Prod.ext
    · change (0 : Fin u → k) + f z = (b.t (0, z)).1
      rw [zero_add]
      rfl
    · exact (b.quotient (0, z)).symm

/-- The labels of the simple modules are transported by the *specified*
first isomorphism; exchanging the two simples is not generally harmless. -/
structure Comparison (k : Type*) [Field k] (S T : Type*) where
  e : S ≃ T
  source : Layer S
  target : Layer T
  hhSame : Matches e source.hh target.hh
  hhNextSame : Matches e source.hhNext target.hhNext
  forward : ∀ x y, Block k (target.imageRank (e x) (e y)) (source.imageRank x y)
    (source.hhNext x y)
  backward : ∀ x y, Block k (source.imageRank x y) (target.imageRank (e x) (e y))
    (source.hhNext x y)

namespace Comparison

variable {k S T : Type*} [Field k] (D : Comparison k S T)

def MatrixEq : Prop := Matches D.e D.source.ext D.target.ext

def TopEq : Prop := Matches D.e D.source.multiplicity D.target.multiplicity

theorem matrix_iff_multiplicity : D.MatrixEq ↔ D.TopEq := by
  constructor <;> intro h x y
  all_goals
    have ha := multiplicity_4_4 D.source x y
    have hb := multiplicity_4_4 D.target (D.e x) (D.e y)
    have hc := D.hhSame x y
    have hd := D.hhNextSame x y
    have he := h x y
    omega

theorem image_ranks (h : D.TopEq) :
    Matches D.e D.source.imageRank D.target.imageRank := by
  intro x y
  have h₁ := D.source.rightExact x y
  have h₂ := D.target.rightExact (D.e x) (D.e y)
  have h₃ := D.hhNextSame x y
  have h₄ := h x y
  omega

theorem repair_both (h : D.TopEq) :
    (∀ x y, (D.forward x y).Repaired) ∧ (∀ x y, (D.backward x y).Repaired) :=
  ⟨fun x y => Block.repair _ (D.image_ranks h x y).symm,
   fun x y => Block.repair _ (D.image_ranks h x y)⟩

/-- Diagonal Ext matrices are invariant under every induced bijection. -/
theorem delta [DecidableEq S] [DecidableEq T]
    (h₁ : ∀ x y, D.source.ext x y = if x = y then 1 else 0)
    (h₂ : ∀ x y, D.target.ext x y = if x = y then 1 else 0) : D.MatrixEq := by
  intro x y
  rw [h₁, h₂]
  simp only [D.e.injective.eq_iff]

end Comparison

/-- Noetherianity is used only to stabilize equality of iterates of a
linear endomorphism; the elementary Hopfian argument works on any type. -/
def StableKernels {M : Type*} (f : M → M) : Prop :=
  ∃ n : ℕ, ∀ x y, f^[n + 1] x = f^[n + 1] y → f^[n] x = f^[n] y

theorem hopfian {M : Type*} {f : M → M} (h : StableKernels f)
    (onto : Function.Surjective f) : Function.Injective f := by
  obtain ⟨n, hn⟩ := h
  intro x y hxy
  obtain ⟨u, rfl⟩ := onto.iterate n x
  obtain ⟨v, rfl⟩ := onto.iterate n y
  apply hn u v
  simpa only [Function.iterate_succ_apply'] using hxy

/-- The correction still needs simultaneous realization by one cocycle,
the two applications of Nakayama, and bar inversion. Forward and reverse
maps need *not* be inverse to one another. -/
structure CriticalLift {k S T : Type*} [Field k] (D : Comparison k S T)
    {First Next : Type*} (drop : Next → First) (f : First) where
  M : Type*
  M' : Type*
  Fwd : Type*
  Rev : Type*
  unary : Fwd → M → M'
  revUnary : Rev → M' → M
  correct : (∀ x y, (D.forward x y).Repaired) → ∃ F, Function.Surjective (unary F)
  correctRev : (∀ x y, (D.backward x y).Repaired) → ∃ G, Function.Surjective (revUnary G)
  noetherian : ∀ F G, StableKernels (revUnary G ∘ unary F)
  barInverse : ∀ F, Function.Bijective (unary F) → ∃ y, drop y = f

theorem CriticalLift.extend {k S T : Type*} [Field k] {D : Comparison k S T}
    {First Next : Type*} {drop : Next → First} {f : First}
    (C : CriticalLift D drop f) (h : D.TopEq) : ∃ y, drop y = f := by
  obtain ⟨a, b⟩ := D.repair_both h
  obtain ⟨F, hf⟩ := C.correct a
  obtain ⟨G, hg⟩ := C.correctRev b
  have hi := hopfian (C.noetherian F G) (hg.comp hf)
  exact C.barInverse F ⟨hi.of_comp, hf⟩


/-! ## The tail of the Postnikov tower. We write r = d−2 throughout. -/

/-- In layers n ≥ d the two difference cocycles are boundaries with zero
unary part. The equations below record this input, not bijectivity of
the resulting lift. -/
structure LaterLift {Current Next : Type*} (drop : Next → Current) (f : Current) where
  M : Type*
  M' : Type*
  u : M → M'
  v : M' → M
  gf : ∀ x, v (u x) = x
  fg : ∀ y, u (v y) = y
  barInverse : Function.Bijective u → ∃ y, drop y = f

theorem LaterLift.extend {Current Next : Type*} {drop : Next → Current} {f : Current}
    (L : LaterLift drop f) : ∃ y, drop y = f :=
  L.barInverse ⟨Function.LeftInverse.injective L.gf, Function.RightInverse.surjective L.fg⟩

/-- One slot is a *whole* Taylor map at fixed arity and fixed input
degrees (not merely its value on one vector). For input sum s and
arity l, need is l−1−s. Slots invisible at stage n are ignored.
Finite compatibility means that every finite list of slots is realized
simultaneously by one finite-stage isomorphism. -/
structure TaylorLimit {P : ℕ → Type*} {Full : Type*} {r : ℕ}
    (drop : ∀ n, P (n + 1) → P n) (ρ : Full → P r) where
  Slot : Type*
  Value : Slot → Type*
  need : Slot → ℕ
  coeff : ∀ n, P n → ∀ x, Value x
  visible : ∀ n (p : P (n + 1)) x, need x ≤ n →
    coeff n (drop n p) x = coeff (n + 1) p x
  ext : ∀ f g : P r, (∀ x, need x ≤ r → coeff r f x = coeff r g x) → f = g
  realizeFinite : ∀ u : ∀ x, Value x,
    (∀ xs : List Slot, ∃ n, ∃ p : P n, ∀ x ∈ xs, need x ≤ n ∧ u x = coeff n p x) →
    ∃ g : Full, ∀ x, need x ≤ r → coeff r (ρ g) x = u x

/-- A single stage bound exists for each finite list of Taylor slots. -/
theorem finite_bound {X : Type*} (need : X → ℕ) (xs : List X) :
    ∃ n, ∀ x ∈ xs, need x ≤ n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max (need a) n, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact le_max_left _ _
    · exact (hn x h).trans (le_max_right _ _)

/-- Construct the actual stable coefficient family. The finite bar
identities and inversion from unary bijectivity remain input via
realizeFinite; compatibility of all infinitely many choices is proved. -/
theorem TaylorLimit.from_chain {P : ℕ → Type*} {Full : Type*} {r : ℕ}
    {drop : ∀ n, P (n + 1) → P n} {ρ : Full → P r}
    (L : TaylorLimit drop ρ) (a : ∀ n, P (r + 1 + n))
    (ha : ∀ n, drop (r + 1 + n) (a (n + 1)) = a n) :
    ∃ g : Full, ρ g = drop r (a 0) := by
  let c := fun n x => L.coeff (r + 1 + n) (a n) x
  have equal : ∀ x n m, n ≤ m → L.need x ≤ r + 1 + n → c n x = c m x := by
    intro x n m hnm hx
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      apply ih.trans
      have h := L.visible (r + 1 + m) (a (m + 1)) x (by omega)
      rw [ha] at h
      exact h
  let u : ∀ x, L.Value x := fun x => c (L.need x) x
  have hu : ∀ n x, L.need x ≤ r + 1 + n → u x = c n x := by
    intro n x hx
    have a₁ := equal x (L.need x) (n + L.need x) (by omega) (by omega)
    have a₂ := equal x n (n + L.need x) (by omega) hx
    exact a₁.trans a₂.symm
  have finite : ∀ xs : List L.Slot, ∃ n, ∃ p : P n,
      ∀ x ∈ xs, L.need x ≤ n ∧ u x = L.coeff n p x := by
    intro xs
    obtain ⟨n, hn⟩ := finite_bound L.need xs
    refine ⟨r + 1 + n, a n, fun x hx => ?_⟩
    have h := hn x hx
    exact ⟨by omega, hu n x (by omega)⟩
  obtain ⟨g, hg⟩ := L.realizeFinite u finite
  refine ⟨g, L.ext _ _ fun x hx => ?_⟩
  exact ((hg x hx).trans (hu 0 x (by omega))).trans (L.visible r (a 0) x hx).symm

/-- Explicit inputs for Theorem 4.3. P n is the type of isomorphisms
between the two minimal sections at depth n. The matrix in compare f
is the Ext^{r+2} matrix, so the case r=0 is allowed. No map between
full models is presumed to exist. -/
structure Postnikov (k : Type*) [Field k] (r : ℕ) (P : ℕ → Type*) (Full S T : Type*)
    (ρ : Full → P r) where
  drop : ∀ n, P (n + 1) → P n
  compare : P r → Comparison k S T
  TopIso : P r → Type*
  splitSemisimple : ∀ f, (compare f).TopEq ↔ Nonempty (TopIso f)
  critical : ∀ f, CriticalLift (compare f) (drop r) f
  later : ∀ n (p : P (r + 1 + n)), LaterLift (drop (r + 1 + n)) p
  taylor : TaylorLimit drop ρ
  preservesExt : ∀ g, (compare (ρ g)).MatrixEq

section Postnikov

variable {k : Type*} [Field k] {r : ℕ} {P : ℕ → Type*} {Full S T : Type*}

theorem Postnikov.extend_of_top {ρ : Full → P r}
    (A : Postnikov k r P Full S T ρ) (f : P r) (h : (A.compare f).TopEq) :
    ∃ g, ρ g = f := by
  obtain ⟨y, hy⟩ := (A.critical f).extend h
  obtain ⟨a, ha, hstep⟩ :=
    compatible_chain (T := fun n => P (r + 1 + n))
      (fun n => A.drop (r + 1 + n)) (fun n p => (A.later n p).extend) y
  obtain ⟨g, hg⟩ := A.taylor.from_chain a hstep
  exact ⟨g, hg.trans ((congrArg (A.drop r) ha).trans hy)⟩

/-- The three conditions of 4.3 for a fixed truncation f. -/
theorem theorem_4_3 {ρ : Full → P r}
    (A : Postnikov k r P Full S T ρ) (f : P r) :
    ((∃ g, ρ g = f) ↔ (A.compare f).MatrixEq) ∧
    ((A.compare f).MatrixEq ↔ Nonempty (A.TopIso f)) := by
  have ht := (A.compare f).matrix_iff_multiplicity
  refine ⟨⟨?_, fun h => A.extend_of_top f (ht.mp h)⟩,
    ht.trans (A.splitSemisimple f)⟩
  rintro ⟨g, rfl⟩
  exact A.preservesExt g

/-- Corollary 4.7. In depth one the prescribed first-section map is
retained, not merely its induced bijection of simples. -/
theorem three_extension {ρ : Full → P 1} [DecidableEq S] [DecidableEq T]
    (A : Postnikov k 1 P Full S T ρ)
    (δ₁ : ∀ f x y, (A.compare f).source.ext x y = if x = y then 1 else 0)
    (δ₂ : ∀ f x y, (A.compare f).target.ext x y = if x = y then 1 else 0) :
    ∀ f : P 1, ∃ g, ρ g = f :=
  fun f => (theorem_4_3 A f).1.mpr ((A.compare f).delta (δ₁ f) (δ₂ f))

end Postnikov


/-- Data from the homological epimorphism, CY duality and the split
simple objects, for one ordered pair (S,T). Hom stands for Hom(T,S).
The geometric source of these equivalences is not formalized here. -/
structure CYPair (k : Type*) [Field k] (same : Prop) (n : ℕ) where
  Hom : Type*
  ExtQ : Type*
  ExtΛ : Type*
  [homAdd : AddCommGroup Hom]
  [homMod : Module k Hom]
  [qAdd : AddCommGroup ExtQ]
  [qMod : Module k ExtQ]
  [lAdd : AddCommGroup ExtΛ]
  [lMod : Module k ExtΛ]
  dimension : n = Module.finrank k ExtQ
  restriction : ExtQ ≃ₗ[k] ExtΛ
  duality : ExtΛ ≃ₗ[k] (Hom →ₗ[k] k)
  split : same → Nonempty (Hom ≃ₗ[k] k)
  orthogonal : ¬ same → Subsingleton Hom

/-- Derive δ from the comparisons, not from an assumed numerical matrix. -/
theorem CYPair.delta {k : Type*} [Field k] {same : Prop} [Decidable same] {n : ℕ}
    (D : CYPair k same n) : n = if same then 1 else 0 := by
  letI := D.homAdd
  letI := D.homMod
  letI := D.qAdd
  letI := D.qMod
  letI := D.lAdd
  letI := D.lMod
  rw [D.dimension, D.restriction.finrank_eq, D.duality.finrank_eq]
  split
  next h =>
    obtain ⟨e⟩ := D.split h
    let E : (D.Hom →ₗ[k] k) ≃ₗ[k] (k →ₗ[k] k) := e.arrowCongr (LinearEquiv.refl k k)
    rw [E.finrank_eq, (LinearMap.ringLmapEquivSelf k k k).finrank_eq, Module.finrank_self]
  next h =>
    letI := D.orthogonal h
    haveI : Subsingleton (D.Hom →ₗ[k] k) :=
      ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    exact Module.finrank_zero_of_subsingleton

#print axioms CYPair.delta

/-! ## The two meanings of "lifts", §§5 and 7 -/

/-- The one-loop zero potential is a separate case, not a quadratic
two-loop minimal presentation. The parameter of the first form is ≥ 1. -/
inductive TwoLoop
  | odd (r : ℕ) (hr : 1 ≤ r)
  | monomial
  | exceptional

inductive DivisorForm
  | plane (w : TwoLoop)
  | line

namespace TwoLoop

def weights : TwoLoop → ℕ × ℕ
  | .odd r _ => (r, 1)
  | .monomial => (1, 1)
  | .exceptional => (3, 2)

/-- Only bidegrees are needed here, not commutative representatives.
The exceptional term of bidegree (3,0) has coefficient 1/3. -/
def terms : TwoLoop → List (ℕ × ℕ)
  | .odd r _ => [(2, 1), (0, 2 * r + 1)]
  | .monomial => [(2, 1)]
  | .exceptional => [(3, 0), (1, 3)]

def weight : TwoLoop → ℕ
  | .odd r _ => 2 * r + 1
  | .monomial => 3
  | .exceptional => 9

def Admissible (w : TwoLoop) : Prop :=
  0 < w.weights.1 ∧ 0 < w.weights.2 ∧
  ∀ p ∈ w.terms, 3 ≤ p.1 + p.2 ∧ p.1 * w.weights.1 + p.2 * w.weights.2 = w.weight

theorem admissible (w : TwoLoop) : w.Admissible := by
  cases w <;> simp [Admissible, weights, terms, weight]
  omega

end TwoLoop

section Lift

variable {k A B : Type*} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {H₁ H₂ Zigzag : Type*}

/-- Signature of the fixed-φ result, instantiated by the §§5.2–5.3 audit.
The transport and the induced H⁰ map appear in the same equality. -/
def FixedCriterion (h₀ : Zigzag → A ≃ₐ[k] B)
    (transport : (A ≃ₐ[k] B) → H₁ ≃ H₂) (K₁ : Set H₁) (K₂ : Set H₂) : Prop :=
  ∀ φ, (∃ z, h₀ z = φ) ↔ transport φ '' K₁ = K₂

/-- A complete pair of Ginzburg models with a common ordinary algebra.
The recognition step outputs *some* dg comparison; neither it nor
right equivalence is required to respect a specified map on H⁰. -/
structure SingleCurve (k A B Zigzag : Type*) [Field k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] where
  isolated₁ : Prop
  isolated₂ : Prop
  support₁ : FiniteDimensional k A ↔ isolated₁
  support₂ : FiniteDimensional k B ↔ isolated₂
  listed : DivisorForm → Prop
  brownWemyss : ¬ isolated₁ → ∃ w, listed w
  Pair : Type*
  models : (A ≃ₐ[k] B) → Nonempty Pair
  RightEq : Pair → Type*
  oneLoop : ∀ p, listed .line → Nonempty (RightEq p)
  homogeneousJets : ∀ p w, listed (.plane w) → w.Admissible → JetData (RightEq p)
  ginzburg : ∀ p, RightEq p → Nonempty Zigzag

theorem SingleCurve.unmarked (G : SingleCurve k A B Zigzag)
    (φ : A ≃ₐ[k] B) (infinite : ¬ FiniteDimensional k A) : Nonempty Zigzag := by
  obtain ⟨p⟩ := G.models φ
  obtain ⟨w, hw⟩ := G.brownWemyss (fun h => infinite (G.support₁.mpr h))
  have h : Nonempty (G.RightEq p) := by
    cases w with
    | line => exact G.oneLoop p hw
    | plane w => exact (G.homogeneousJets p w hw w.admissible).finish
  obtain ⟨e⟩ := h
  exact G.ginzburg p e

/-- Scalar dimension finiteness goes across an *algebra* equivalence;
no equality of the two centres or of their base parameters is required. -/
theorem finite_across (φ : A ≃ₐ[k] B) : FiniteDimensional k A ↔ FiniteDimensional k B := by
  constructor
  · intro h
    exact φ.toLinearEquiv.finiteDimensional
  · intro h
    exact φ.symm.toLinearEquiv.finiteDimensional

variable {h₀ : Zigzag → A ≃ₐ[k] B} {transport : (A ≃ₐ[k] B) → H₁ ≃ H₂}
  {K₁ : Set H₁} {K₂ : Set H₂}

/-- In the isolated case HH³ with the zero coefficient is a singleton.
A cyclic submodule is nonempty even when the generator is zero. In
fact vanishing on the target alone suffices for this implication. -/
theorem isolated_lift (criterion : FixedCriterion h₀ transport K₁ K₂)
    (φ : A ≃ₐ[k] B) (finite : FiniteDimensional k A)
    (vanish : FiniteDimensional k B → Subsingleton H₂)
    (hit₁ : K₁.Nonempty) (hit₂ : K₂.Nonempty) : ∃ z, h₀ z = φ := by
  apply (criterion φ).mpr
  have h := vanish ((finite_across φ).mp finite)
  obtain ⟨x, hx⟩ := hit₁
  obtain ⟨y, hy⟩ := hit₂
  apply Set.ext
  intro u
  exact ⟨fun _ => (h.elim y u) ▸ hy, fun _ => ⟨x, hx, h.elim _ u⟩⟩

variable {R₁ R₂ : ℕ → Type*} [∀ n, CommRing (R₁ n)] [∀ n, CommRing (R₂ n)]
  [∀ n, Algebra k (R₁ n)] [∀ n, Algebra k (R₂ n)]
  {s t : Split} {Supported Full : Type*}

/-- Theorem 5.3, consequences. Passing from thick(M) to the full dg
category by this route requires a generation argument in addition
to the finite-endomorphism restriction. -/
theorem recovery_5_3 (C : Classification k R₁ R₂ s t Supported Full)
    (D : QuotientRoute Zigzag Supported) (dim : s.dim = t.dim)
    (generates : D.Periodic → Nonempty Full)
    (criterion : FixedCriterion h₀ transport K₁ K₂)
    (φ : A ≃ₐ[k] B) (carry : transport φ '' K₁ = K₂) :
    (∃ z, h₀ z = φ) ∧ Nonempty Full ∧ Nonempty (R₁ 0 ≃ₐ[k] R₂ 0) := by
  obtain ⟨z, hz⟩ := (criterion φ).mpr carry
  obtain ⟨q⟩ := D.forget z
  obtain ⟨p⟩ := D.periodic q
  exact ⟨⟨z, hz⟩, generates p, fixed_dimension C dim (D.cut.cut p)⟩

/-- Corollary 5.4: every *specified* ordinary equivalence lifts. -/
theorem corollary_5_4 (C : Classification k R₁ R₂ s t Supported Full)
    (D : QuotientRoute Zigzag Supported) (dim : s.dim = t.dim)
    (criterion : FixedCriterion h₀ transport K₁ K₂)
    (φ : A ≃ₐ[k] B) (finite : FiniteDimensional k A)
    (vanish : FiniteDimensional k B → Subsingleton H₂)
    (hit₁ : K₁.Nonempty) (hit₂ : K₂.Nonempty) :
    (∃ z, h₀ z = φ) ∧ Nonempty (R₁ 0 ≃ₐ[k] R₂ 0) := by
  obtain ⟨z, hz⟩ := isolated_lift criterion φ finite vanish hit₁ hit₂
  obtain ⟨q⟩ := D.forget z
  exact ⟨⟨z, hz⟩, proposition_4_2 C D dim q⟩

/-- Corollary 7.8. Only the first branch produces a witness inducing
the given φ. The weaker common conclusion is intentional. -/
theorem corollary_7_8 (C : Classification k R₁ R₂ s t Supported Full)
    (D : QuotientRoute Zigzag Supported) (dim : s.dim = t.dim)
    (G : SingleCurve k A B Zigzag)
    (criterion : FixedCriterion h₀ transport K₁ K₂)
    (φ : A ≃ₐ[k] B) (vanish : G.isolated₂ → Subsingleton H₂)
    (hit₁ : K₁.Nonempty) (hit₂ : K₂.Nonempty) :
    Nonempty Zigzag ∧ Nonempty (R₁ 0 ≃ₐ[k] R₂ 0) := by
  by_cases h : FiniteDimensional k A
  · obtain ⟨⟨z, _⟩, hi⟩ := corollary_5_4 C D dim criterion φ h
      (fun hB => vanish (G.support₂.mp hB)) hit₁ hit₂
    exact ⟨⟨z⟩, hi⟩
  · obtain ⟨z⟩ := G.unmarked φ h
    obtain ⟨q⟩ := D.forget z
    exact ⟨⟨z⟩, proposition_4_2 C D dim q⟩

/-- The contrapositive applies even to an unmarked comparison. -/
theorem no_transport_of_distinct_bases (C : Classification k R₁ R₂ s t Supported Full)
    (D : QuotientRoute Zigzag Supported) (dim : s.dim = t.dim)
    (criterion : FixedCriterion h₀ transport K₁ K₂)
    (distinct : ¬ Nonempty (R₁ 0 ≃ₐ[k] R₂ 0)) (φ : A ≃ₐ[k] B) :
    transport φ '' K₁ ≠ K₂ := by
  intro carry
  obtain ⟨z, _⟩ := (criterion φ).mpr carry
  obtain ⟨q⟩ := D.forget z
  exact distinct (proposition_4_2 C D dim q)

/-- Corollary 8.5, the orbit argument only. The separation of bases is
an input from Theorem 8.1, not a result of this proof. Markings and
the intermediate automorphism are not assumed to be identities. -/
theorem corollary_8_5 {I Common H : Type*} [Ring Common] [Algebra k Common]
    (C : Classification k R₁ R₂ s t Supported Full)
    (D : QuotientRoute Zigzag Supported) (dim : s.dim = t.dim)
    (criterion : FixedCriterion h₀ transport K₁ K₂)
    (c c' : I) (separation : Nonempty (R₁ 0 ≃ₐ[k] R₂ 0) → c = c')
    (α : A ≃ₐ[k] Common) (α' : B ≃ₐ[k] Common) (β : Common ≃ₐ[k] Common)
    (a : H₁ ≃ H) (a' : H₂ ≃ H) (b : H ≃ H)
    (functorial : ∀ x, a' (transport ((α.trans β).trans α'.symm) x) = b (a x))
    (orbit : b '' (a '' K₁) = a' '' K₂) : c = c' := by
  let φ := (α.trans β).trans α'.symm
  have carry : transport φ '' K₁ = K₂ := by
    apply (Set.image_injective.mpr a'.injective)
    rw [Set.image_image, ← orbit, Set.image_image]
    exact congrArg (fun g => Set.image g K₁) (funext functorial)
  obtain ⟨z, _⟩ := (criterion φ).mpr carry
  obtain ⟨q⟩ := D.forget z
  exact separation (proposition_4_2 C D dim q)

end Lift


/-! ## Edge controls. These are tests of the reductions, not dg examples. -/

namespace Controls

/-- A raw transition map can fail to be surjective even though the
eventual-image argument applies. This is a two-point tower of sets,
not an assertion about an algebraic group used in the manuscript. -/
def project (m n : ℕ) (_ : n ≤ m) (b : Bool) : Bool :=
  if m = n then b else true

theorem jets_not_surjective :
    (¬ Function.Surjective (project 1 0 (by decide))) ∧
    (∃ a : ℕ → Bool, ∀ n, project (n + 1) n (Nat.le_succ n) (a (n + 1)) = a n) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h false
    simp [project] at hx
  · apply compatible_jets (T := fun _ => Bool) project
    · intro m r n hrm hnr x
      by_cases h : r = n
      · subst r
        simp [project]
      · have h' : m ≠ n := by omega
        simp [project, h, h']
    · exact fun _ => ⟨true⟩
    · intro n
      refine ⟨n + 1, Nat.le_succ n, fun m hm => ?_⟩
      have hmn : m ≠ n := by omega
      simp [project, hmn]

/-- The matching of simple labels matters before the δ specialization. -/
def skew (x y : Bool) : ℕ := if x && y then 1 else 0

def swapBool : Bool ≃ Bool :=
  ⟨not, not, Bool.not_not, Bool.not_not⟩

theorem wrong_label : ¬ Matches swapBool skew skew := by
  intro h
  have bad : 1 = (0 : ℕ) := h true true
  exact Nat.one_ne_zero bad

/-- A disagreement at one pair of simple modules blocks even a single
chosen f. This is the obstruction illustrated in Example 4.8, not a
calculation of that example's Ext groups. -/
theorem matrix_obstruction {k : Type*} [Field k] {r : ℕ} {P : ℕ → Type*}
    {Full S T : Type*} {ρ : Full → P r}
    (A : Postnikov k r P Full S T ρ) (f : P r) (x y : S)
    (bad : (A.compare f).source.ext x y ≠
      (A.compare f).target.ext ((A.compare f).e x) ((A.compare f).e y)) :
    ¬ ∃ g, ρ g = f := fun h => bad ((theorem_4_3 A f).1.mp h x y)

/-- An identity comparison is available but a chosen H⁰ automorphism
can fail to carry the distinguished subset. No claim that this tiny
set-theoretic example comes from an NCCR is made. -/
theorem unmarked_not_specified :
    (∃ e : Bool ≃ Bool, e '' ({true} : Set Bool) = {true}) ∧
    swapBool '' ({true} : Set Bool) ≠ {true} := by
  constructor
  · exact ⟨Equiv.refl _, by simp⟩
  · simp [swapBool]

end Controls

#print axioms compatible_jets
#print axioms align_pairs
#print axioms theorem_2_1
#print axioms fixed_dimension
#print axioms proposition_4_2
#print axioms multiplicity_4_4
#print axioms Block.repair
#print axioms Comparison.matrix_iff_multiplicity
#print axioms hopfian
#print axioms CriticalLift.extend
#print axioms TaylorLimit.from_chain
#print axioms theorem_4_3
#print axioms three_extension
#print axioms TwoLoop.admissible
#print axioms recovery_5_3
#print axioms corollary_5_4
#print axioms corollary_7_8
#print axioms corollary_8_5
#print axioms Controls.jets_not_surjective
#print axioms Controls.wrong_label
#print axioms Controls.matrix_obstruction
#print axioms Controls.unmarked_not_specified

end HigherReconstruction.Spine

