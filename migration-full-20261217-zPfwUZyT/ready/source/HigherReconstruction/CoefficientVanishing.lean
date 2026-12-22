import HigherReconstruction.CriticalCorrection

/-!
# Lemma 4.4: coefficient vanishing and a constructor for Cover.kernel_exact

At one fixed degree p>d, write C, D, E for the normalized cochains in
degrees p−1, p, p+1. The comparison (4.2) is supplied only for simple
factors, and the Ext bound only for simple pairs. No Hochschild vanishing
for the entire coefficient module, or for finite-length extensions of
the simple factors, is assumed. This file handles the two dévissages:
finite composition series and passage to a complete inverse limit.

The application at p=d+1 produces Critical.Cover, discharging the
kernel_exact field used in the critical correction.
-/

namespace HigherReconstruction.Spine.Coefficients

structure Slice where
  C : Type*
  D : Type*
  E : Type*
  [addC : AddCommGroup C]
  [addD : AddCommGroup D]
  [addE : AddCommGroup E]
  d : C →+ D
  next : D →+ E
  square : ∀ x, next (d x) = 0

attribute [instance] Slice.addC Slice.addD Slice.addE

namespace Slice

variable (X : Slice)

/-- Boundaries are a subgroup of the cycles, not of a freely chosen quotient. -/
def boundary : X.C →+ X.next.ker where
  toFun x := ⟨X.d x, AddMonoidHom.mem_ker.mpr (X.square x)⟩
  map_zero' := Subtype.ext (map_zero X.d)
  map_add' x y := Subtype.ext (map_add X.d x y)

abbrev H := X.next.ker ⧸ X.boundary.range

def Exact : Prop := ∀ z, X.next z = 0 → ∃ h, X.d h = z

theorem exact_iff : X.Exact ↔ Subsingleton X.H := by
  constructor
  · intro h
    have trivial : ∀ a : X.H, a = 0 := by
      intro a
      induction a using QuotientAddGroup.induction_on with
      | H z =>
        apply (QuotientAddGroup.eq_zero_iff _).mpr
        obtain ⟨w, hw⟩ := h z.val (AddMonoidHom.mem_ker.mp z.property)
        exact ⟨w, Subtype.ext hw⟩
    exact ⟨fun a b => (trivial a).trans (trivial b).symm⟩
  · intro h z hz
    let Z : X.next.ker := ⟨z, AddMonoidHom.mem_ker.mpr hz⟩
    have hb : Z ∈ X.boundary.range :=
      (QuotientAddGroup.eq_zero_iff Z).mp (h.elim _ 0)
    obtain ⟨w, hw⟩ := hb
    exact ⟨w, congrArg Subtype.val hw⟩

end Slice

/-- Morphism of the three relevant degrees of the cochain complexes. -/
structure Map (X Y : Slice) where
  low : X.C →+ Y.C
  mid : X.D →+ Y.D
  high : X.E →+ Y.E
  comm : ∀ x, mid (X.d x) = Y.d (low x)
  commNext : ∀ x, high (X.next x) = Y.next (mid x)

/-- Only surjectivity in degree p−1 is used. -/
structure Projection (X Y : Slice) extends Map X Y where
  onto : Function.Surjective low

/-- The kernel coefficients: just the portions of exactness actually used. -/
structure Kernel (K : Slice) {X Y : Slice} (p : Projection X Y) where
  inc : Map K X
  low : ∀ x, p.low (inc.low x) = 0
  mid : ∀ y, p.mid y = 0 → ∃ x, inc.mid x = y
  high : Function.Injective inc.high

section Lifting

variable {K X Y : Slice} {p : Projection X Y}

theorem Kernel.primitives (H : Kernel K p) (vanish : K.Exact) :
    ∀ z, p.mid z = 0 → X.next z = 0 → ∃ h, p.low h = 0 ∧ X.d h = z := by
  intro z hz hc
  obtain ⟨k, rfl⟩ := H.mid z hz
  have h : K.next k = 0 := H.high (by rw [H.inc.commNext, hc, map_zero])
  obtain ⟨a, ha⟩ := vanish k h
  exact ⟨H.inc.low a, H.low a, by rw [← H.inc.comm, ha]⟩

/-- Given a *specific* primitive x downstairs, lift it to a primitive
of the specified z upstairs. Merely proving existence at each order
separately would not establish this. -/
theorem Kernel.lift (H : Kernel K p) (vanish : K.Exact)
    (z : X.D) (hz : X.next z = 0) (x : Y.C) (hx : Y.d x = p.mid z) :
    ∃ y, X.d y = z ∧ p.low y = x := by
  obtain ⟨a, ha⟩ := p.onto x
  have hm : p.mid (X.d a - z) = 0 := by rw [map_sub, p.comm, ha, hx, sub_self]
  have hc : X.next (X.d a - z) = 0 := by rw [map_sub, X.square, hz, sub_self]
  obtain ⟨b, hb, hd⟩ := H.primitives vanish _ hm hc
  exact ⟨a - b, by rw [map_sub, hd, sub_sub_cancel], by rw [map_sub, ha, hb, sub_zero]⟩

theorem Kernel.extension (H : Kernel K p) (hK : K.Exact) (hY : Y.Exact) : X.Exact := by
  intro z hz
  have h : Y.next (p.mid z) = 0 := by rw [← p.commNext, hz, map_zero]
  obtain ⟨x, hx⟩ := hY _ h
  obtain ⟨y, hy, _⟩ := H.lift hK z hz x hx
  exact ⟨y, hy⟩

end Lifting

/-- A finite composition tree with simple leaves. In the intended
application I indexes ordered pairs of simple modules and Ext i is
Ext^p_Q(S,T), not the Hochschild group for a general bimodule. -/
inductive FiniteFactors {I : Type*} (Ext : I → Type*) : Slice → Prop where
  | zero {X} (trivial : Subsingleton X.D) : FiniteFactors Ext X
  | simple {X} (i : I) (comparison : X.H ≃ Ext i) : FiniteFactors Ext X
  | extension {K X Y} (p : Projection X Y) (H : Kernel K p)
      (sub : FiniteFactors Ext K) (quot : FiniteFactors Ext Y) : FiniteFactors Ext X

theorem FiniteFactors.vanish {I : Type*} {Ext : I → Type*} {X : Slice}
    (F : FiniteFactors Ext X) (bound : ∀ i, Subsingleton (Ext i)) : X.Exact := by
  induction F with
  | zero h => exact fun _ _ => ⟨0, h.elim _ _⟩
  | simple i e => exact (Slice.exact_iff _).mpr (e.subsingleton_congr.mpr (bound i))
  | extension p H _ _ a b => exact H.extension a b


/-- Level n corresponds to V/𝔪^{n+1}V. The kernel at each transition
has its own finite composition tree; only level zero needs one too.
Completeness in degree p−1 and separatedness in degree p are distinct
inputs. There is no hypothesis of surjectivity on spaces of cocycles. -/
structure Complete {I : Type*} (Ext : I → Type*) (X : Slice) where
  level : ℕ → Slice
  step : ∀ n, Projection (level (n + 1)) (level n)
  fibre : ℕ → Slice
  identify : ∀ n, Kernel (fibre n) (step n)
  first : FiniteFactors Ext (level 0)
  factors : ∀ n, FiniteFactors Ext (fibre n)
  atLevel : ∀ n, Map X (level n)
  coherent : ∀ n z, (step n).mid ((atLevel (n + 1)).mid z) = (atLevel n).mid z
  complete : ∀ a : ∀ n, (level n).C, (∀ n, (step n).low (a (n + 1)) = a n) →
    ∃ h, ∀ n, (atLevel n).low h = a n
  separated : ∀ a b, (∀ n, (atLevel n).mid a = (atLevel n).mid b) → a = b

section Complete

variable {I : Type*} {Ext : I → Type*} {K X Y : Slice}

/-- Lemma 4.4, the finite dévissage and the compatible-primitive
argument. Unlike the transporter argument in §3, a chosen primitive
at the initial stage is kept *on the nose*. -/
theorem Complete.vanish (L : Complete Ext X) (bound : ∀ i, Subsingleton (Ext i)) :
    X.Exact := by
  intro z hz
  let T := fun n => {x : (L.level n).C // (L.level n).d x = (L.atLevel n).mid z}
  have closed (n : ℕ) : (L.level n).next ((L.atLevel n).mid z) = 0 := by
    rw [← (L.atLevel n).commNext, hz, map_zero]
  let drop : ∀ n, T (n + 1) → T n := fun n x =>
    ⟨(L.step n).low x.val, by rw [← (L.step n).comm, x.property, L.coherent]⟩
  have lift : ∀ n (a : T n), ∃ b, drop n b = a := by
    intro n a
    have ha : (L.level n).d a.val = (L.step n).mid ((L.atLevel (n + 1)).mid z) :=
      a.property.trans (L.coherent n z).symm
    obtain ⟨b, hb, he⟩ := (L.identify n).lift ((L.factors n).vanish bound)
      _ (closed (n + 1)) a.val ha
    exact ⟨⟨b, hb⟩, Subtype.ext he⟩
  obtain ⟨x, hx⟩ := L.first.vanish bound _ (closed 0)
  obtain ⟨a, _, hstep⟩ := compatible_chain drop lift ⟨x, hx⟩
  obtain ⟨h, hlevel⟩ := L.complete (fun n => (a n).val)
    (fun n => congrArg Subtype.val (hstep n))
  exact ⟨h, L.separated _ _ fun n => by
    rw [(L.atLevel n).comm, hlevel, (a n).property]⟩

/-- Input reduction for Critical.Realization.input: kernel_exact now
follows from (4.2) on simples, the bound on their Ext groups, and
the structural cochain and adic-completion inputs above. -/
def Complete.toCover {p : Projection X Y} (L : Complete Ext K)
    (inclusion : Kernel K p) (bound : ∀ i, Subsingleton (Ext i)) :
    Critical.Cover Y.C Y.D Y.d where
  C := X.C
  D := X.D
  E := X.E
  d := X.d
  next := X.next
  p := p.low
  q := p.mid
  onto := p.onto
  commutes := p.comm
  square := X.square
  kernel_exact := inclusion.primitives (L.vanish bound)

/-- The resulting lift changes the top neither by a boundary nor by
a representative choice: its projection is the specified cocycle. -/
theorem Complete.lift_top {p : Projection X Y} (L : Complete Ext K)
    (inclusion : Kernel K p) (bound : ∀ i, Subsingleton (Ext i))
    (x : Y.C) (hx : Y.d x = 0) :
    ∃ z, p.low z = x ∧ X.d z = 0 :=
  (L.toCover inclusion bound).lift x hx

end Complete

/-! ### Why completeness of the coefficients suffices

For fixed total degree p, the cochain space can be represented by Hom(W,V)
for the appropriate degree component of the normalized bar construction.
Only the coefficient system V ≅ lim Vₙ is required to be complete and
separated. We construct the limiting linear map, proving additivity and
scalar compatibility by testing every quotient. -/

structure Adic (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    (Vn : ℕ → Type*) [∀ n, AddCommGroup (Vn n)] [∀ n, Module k (Vn n)] where
  reduce : ∀ n, V →ₗ[k] Vn n
  step : ∀ n, Vn (n + 1) →ₗ[k] Vn n
  commutes : ∀ n v, step n (reduce (n + 1) v) = reduce n v
  complete : ∀ a : ∀ n, Vn n, (∀ n, step n (a (n + 1)) = a n) →
    ∃ v, ∀ n, reduce n v = a n
  separated : ∀ v w, (∀ n, reduce n v = reduce n w) → v = w

section Adic

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {Vn : ℕ → Type*} [∀ n, AddCommGroup (Vn n)] [∀ n, Module k (Vn n)]
    {W : Type*} [AddCommGroup W] [Module k W]

theorem Adic.hom_limit (L : Adic k V Vn) (f : ∀ n, W →ₗ[k] Vn n)
    (compatible : ∀ n x, L.step n (f (n + 1) x) = f n x) :
    ∃ g : W →ₗ[k] V, ∀ n x, L.reduce n (g x) = f n x := by
  have point (x : W) : ∃ v, ∀ n, L.reduce n v = f n x :=
    L.complete (fun n => f n x) (fun n => compatible n x)
  let v := fun x => Classical.choose (point x)
  have hv (n : ℕ) (x : W) : L.reduce n (v x) = f n x :=
    Classical.choose_spec (point x) n
  let g : W →ₗ[k] V :=
    { toFun := v
      map_add' := fun x y => L.separated _ _ fun n => by
        rw [hv, map_add, map_add, hv, hv]
      map_smul' := fun c x => L.separated _ _ fun n => by
        change L.reduce n (v (c • x)) = L.reduce n (c • v x)
        rw [hv, map_smul, map_smul, hv] }
  exact ⟨g, hv⟩

/-- Coordinates of cochains in one total degree, compatible with
projection of their values. No finiteness is required of the source W. -/
structure HomCharts (L : Adic k V Vn) (W : Type*) [AddCommGroup W] [Module k W]
    {Whole : Type*} {Level : ℕ → Type*} (part : ∀ n, Whole → Level n)
    (drop : ∀ n, Level (n + 1) → Level n) where
  whole : Whole ≃ (W →ₗ[k] V)
  stage : ∀ n, Level n ≃ (W →ₗ[k] Vn n)
  reduce : ∀ n f x, stage n (part n f) x = L.reduce n (whole f x)
  lower : ∀ n g x, stage n (drop n g) x = L.step n (stage (n + 1) g x)

variable {L : Adic k V Vn} {Whole : Type*} {Level : ℕ → Type*}
    {part : ∀ n, Whole → Level n} {drop : ∀ n, Level (n + 1) → Level n}

theorem HomCharts.coherent (C : HomCharts L W part drop) (n : ℕ) (z : Whole) :
    drop n (part (n + 1) z) = part n z := by
  apply (C.stage n).injective
  apply LinearMap.ext
  intro x
  rw [C.lower, C.reduce, C.reduce, L.commutes]

theorem HomCharts.separated (C : HomCharts L W part drop) (a b : Whole)
    (h : ∀ n, part n a = part n b) : a = b := by
  apply C.whole.injective
  apply LinearMap.ext
  intro x
  exact L.separated _ _ fun n => by rw [← C.reduce, ← C.reduce, h n]

theorem HomCharts.complete (C : HomCharts L W part drop) (a : ∀ n, Level n)
    (h : ∀ n, drop n (a (n + 1)) = a n) :
    ∃ z, ∀ n, part n z = a n := by
  have step (n : ℕ) (x : W) :
      L.step n (C.stage (n + 1) (a (n + 1)) x) = C.stage n (a n) x := by
    rw [← C.lower, h n]
  obtain ⟨g, hg⟩ := L.hom_limit (fun n => C.stage n (a n)) step
  refine ⟨C.whole.symm g, fun n => (C.stage n).injective ?_⟩
  apply LinearMap.ext
  intro x
  rw [C.reduce, Equiv.apply_symm_apply, hg]

/-- Constructor that avoids separate completion or separatedness axioms
on *cochains*. The two degrees may have different bar sources W and W'. -/
def Complete.from_charts {I : Type*} {Ext : I → Type*} {X : Slice}
    (level : ℕ → Slice) (step : ∀ n, Projection (level (n + 1)) (level n))
    (fibre : ℕ → Slice) (identify : ∀ n, Kernel (fibre n) (step n))
    (first : FiniteFactors Ext (level 0)) (factors : ∀ n, FiniteFactors Ext (fibre n))
    (atLevel : ∀ n, Map X (level n))
    {W' : Type*} [AddCommGroup W'] [Module k W']
    (low : HomCharts L W (Whole := X.C) (Level := fun n => (level n).C)
      (fun n => (atLevel n).low) (fun n => (step n).low))
    (mid : HomCharts L W' (Whole := X.D) (Level := fun n => (level n).D)
      (fun n => (atLevel n).mid) (fun n => (step n).mid)) :
    Complete Ext X where
  level := level
  step := step
  fibre := fibre
  identify := identify
  first := first
  factors := factors
  atLevel := atLevel
  coherent := mid.coherent
  complete := low.complete
  separated := mid.separated

end Adic

#print axioms Adic.hom_limit
#print axioms HomCharts.complete
#print axioms Complete.from_charts

#print axioms Slice.exact_iff
#print axioms Kernel.lift
#print axioms FiniteFactors.vanish
#print axioms Complete.vanish
#print axioms Complete.toCover
#print axioms Complete.lift_top

end HigherReconstruction.Spine.Coefficients

