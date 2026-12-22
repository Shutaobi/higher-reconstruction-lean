import HigherReconstruction.PeifferAdjoinCompare
import HigherReconstruction.CompletedFiltration

/-!
# Multiplicative good truncation at the first Postnikov section

The underlying good truncation and its chain maps are imported from
CompletedFiltration. Here the actual multiplication descends through
degree-zero cycles and yields a strict Peiffer fragment, including the
induced arrows and their cohomology comparisons.
-/

noncomputable section
namespace HigherReconstruction.GoodDGCut

open TwoTerm

/-- A ℤ-graded dg algebra in an ambient algebra. The comparison never
needs an internal direct sum proof for intermediate objects: operations
on its stated homogeneous components suffice. -/
structure Model (k R : Type*) [Field k] [Ring R] [Algebra k R] where
  gr : CompletedFiltration.Grading k R
  one₀ : (1 : R) ∈ gr.C 0
  mulC : ∀ {m n : ℤ} {a b : R}, a ∈ gr.C m → b ∈ gr.C n → a*b ∈ gr.C (m+n)
  leibniz : ∀ {m : ℤ} {a : R}, a ∈ gr.C m → ∀ b : R,
    gr.d (a*b) = gr.d a*b + (-1 : k)^m.natAbs • (a*gr.d b)

namespace Model

variable {k R : Type*} [Field k] [Ring R] [Algebra k R] (X : Model k R)

abbrev cut := CompletedFiltration.truncate X.gr

theorem d_one : X.gr.d (1 : R) = 0 := by
  have hh := X.leibniz X.one₀ 1
  simp only [mul_one, one_mul, Int.natAbs_zero, pow_zero, one_smul] at hh
  exact add_left_cancel (show X.gr.d 1 + X.gr.d 1 = X.gr.d 1 + 0 by rw [add_zero, ← hh])

theorem d_cut_zero (a : R) (h : a ∈ X.cut.C 0) : X.gr.d a = 0 :=
  ((CompletedFiltration.truncate_zero X.gr).le h).2

theorem d_mul_zero {a : R} (ha : a ∈ X.cut.C 0) (b : R) :
    X.gr.d (a*b) = a * X.gr.d b := by
  rw [X.leibniz (CompletedFiltration.truncate_le X.gr 0 ha),
    X.d_cut_zero a ha, zero_mul, zero_add, Int.natAbs_zero, pow_zero, one_smul]

theorem d_zero_mul (a : R) {b : R} (hb : b ∈ X.cut.C 0) {m : ℤ} (ha : a ∈ X.gr.C m) :
    X.gr.d (a*b) = X.gr.d a * b := by
  rw [X.leibniz ha, X.d_cut_zero b hb, mul_zero, smul_zero, add_zero]

theorem cut_mul {m n : ℤ} {a b : R} (ha : a ∈ X.cut.C m) (hb : b ∈ X.cut.C n) :
    a*b ∈ X.cut.C (m+n) := by
  by_cases hm : m > 0
  · rw [CompletedFiltration.truncate_pos _ hm, Submodule.mem_bot] at ha
    rw [ha,zero_mul]
    exact (X.cut.C _).zero_mem
  by_cases hn : n > 0
  · rw [CompletedFiltration.truncate_pos _ hn, Submodule.mem_bot] at hb
    rw [hb,mul_zero]
    exact (X.cut.C _).zero_mem
  have h := X.mulC (CompletedFiltration.truncate_le X.gr m ha)
    (CompletedFiltration.truncate_le X.gr n hb)
  by_cases hs : m+n < 0
  · rwa [CompletedFiltration.truncate_neg _ hs]
  · have hm₀ : m = 0 := by omega
    have hn₀ : n = 0 := by omega
    subst m n
    simp only [add_zero] at h ⊢
    rw [CompletedFiltration.truncate_zero]
    exact ⟨h, (X.d_mul_zero ha b).trans (by rw [X.d_cut_zero b hb,mul_zero])⟩

theorem cut_one : (1 : R) ∈ X.cut.C 0 := by
  rw [CompletedFiltration.truncate_zero]
  exact ⟨X.one₀,X.d_one⟩

/-- The actual algebra of degree-zero cycles, not the full ambient
degree-zero component. -/
def even : Subalgebra k R where
  carrier := X.cut.C 0
  one_mem' := X.cut_one
  zero_mem' := (X.cut.C 0).zero_mem
  add_mem' := (X.cut.C 0).add_mem
  mul_mem' := X.cut_mul (m := 0) (n := 0)
  algebraMap_mem' r := by
    have h : r • (1:R) = algebraMap k R r := by rw [Algebra.smul_def,mul_one]
    exact h ▸ (X.cut.C 0).smul_mem r X.cut_one

abbrev odd := X.cut.C (-1)
abbrev deep := X.cut.C (-2)

def l (n : ℤ) : X.even →ₗ[k] (X.cut.C n) →ₗ[k] (X.cut.C n) :=
  LinearMap.mk₂ k (fun a u => ⟨a.val*u.val, by
    simpa only [zero_add] using (X.cut_mul (m := 0) a.property u.property)⟩)
    (fun a b c => Subtype.ext (add_mul a.val b.val c.val))
    (fun t a c => Subtype.ext (smul_mul_assoc t a.val c.val))
    (fun a b c => Subtype.ext (mul_add a.val b.val c.val))
    (fun t a c => Subtype.ext (mul_smul_comm t a.val c.val))

def r (n : ℤ) : X.even →ₗ[k] (X.cut.C n) →ₗ[k] (X.cut.C n) :=
  LinearMap.mk₂ k (fun a u => ⟨u.val*a.val, by
    simpa only [add_zero] using (X.cut_mul (n := 0) u.property a.property)⟩)
    (fun a b c => Subtype.ext (mul_add c.val a.val b.val))
    (fun t a c => Subtype.ext (mul_smul_comm t c.val a.val))
    (fun a b c => Subtype.ext (add_mul b.val c.val a.val))
    (fun t a c => Subtype.ext (smul_mul_assoc t c.val a.val))

def pp : X.odd →ₗ[k] X.odd →ₗ[k] X.deep :=
  LinearMap.mk₂ k (fun a b => ⟨a.val*b.val, X.cut_mul (m := -1) (n := -1) a.property b.property⟩)
    (fun a b c => Subtype.ext (add_mul a.val b.val c.val))
    (fun t a c => Subtype.ext (smul_mul_assoc t a.val c.val))
    (fun a b c => Subtype.ext (mul_add a.val b.val c.val))
    (fun t a c => Subtype.ext (mul_smul_comm t a.val c.val))

end Model
end HigherReconstruction.GoodDGCut
end

noncomputable section
namespace HigherReconstruction.GoodDGCut

open TwoTerm

namespace Model

variable {k R : Type*} [Field k] [Ring R] [Algebra k R] (X : Model k R)


def actions : Actions X.even X.odd where
  L := IdempotentWords.toAction (X.l (-1))
  R := IdempotentWords.toAction (X.r (-1))
  ll a b u := Subtype.ext (mul_assoc a.val b.val u.val).symm
  rr a b u := Subtype.ext (mul_assoc u.val a.val b.val)
  lr a b u := Subtype.ext (mul_assoc a.val u.val b.val).symm

theorem actions_scalar : BalancedModel.Scalars k X.actions where
  left c u := Subtype.ext (Algebra.smul_def c u.val).symm
  right c u := Subtype.ext ((Algebra.commutes c u.val).symm.trans (Algebra.smul_def c u.val).symm)

def d₁ : X.odd →ₗ[k] X.even where
  toFun a := ⟨X.gr.d a.val, X.cut.shift (n := -1) a.property⟩
  map_add' a b := Subtype.ext (map_add X.gr.d a.val b.val)
  map_smul' c a := Subtype.ext (map_smul X.gr.d c a.val)

def d₂ : X.deep →ₗ[k] X.odd where
  toFun a := ⟨X.gr.d a.val, X.cut.shift (n := -2) a.property⟩
  map_add' a b := Subtype.ext (map_add X.gr.d a.val b.val)
  map_smul' c a := Subtype.ext (map_smul X.gr.d c a.val)

theorem d_odd_odd (a b : X.odd) :
    X.gr.d (a.val*b.val) = X.gr.d a.val*b.val - a.val*X.gr.d b.val := by
  have h := X.leibniz (CompletedFiltration.truncate_le X.gr (-1) a.property) b.val
  change X.gr.d (a.val*b.val) = X.gr.d a.val*b.val + (-1:k)^1 • (a.val*X.gr.d b.val) at h
  rw [pow_one, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

def fragment : Fragment k X.even X.odd X.deep where
  act := X.actions
  scalar := X.actions_scalar
  d₁ := X.d₁
  d₂ := X.d₂
  L₂ := X.l (-2)
  R₂ := X.r (-2)
  product := X.pp
  dd u := Subtype.ext (X.gr.sq u.val)
  left₁ z u := Subtype.ext (X.d_mul_zero z.property u.val)
  right₁ z u := Subtype.ext (X.d_zero_mul u.val z.property
    (CompletedFiltration.truncate_le X.gr (-1) u.property))
  left₂ z u := Subtype.ext (X.d_mul_zero z.property u.val)
  right₂ z u := Subtype.ext (X.d_zero_mul u.val z.property
    (CompletedFiltration.truncate_le X.gr (-2) u.property))
  leibniz a b := Subtype.ext (X.d_odd_odd a b)

end Model
end HigherReconstruction.GoodDGCut
end

noncomputable section
namespace HigherReconstruction.GoodDGCut

open TwoTerm

variable {k R S : Type*} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]

/-- Actual grade-preserving unital dg algebra maps, not assigned
cohomology arrows. -/
structure Arrow (X : Model k R) (Y : Model k S) where
  alg : R →ₐ[k] S
  graded : ∀ {n : ℤ} {a : R}, a ∈ X.gr.C n → alg a ∈ Y.gr.C n
  comm : ∀ a : R, alg (X.gr.d a) = Y.gr.d (alg a)

namespace Arrow

variable {X : Model k R} {Y : Model k S} (f : Arrow X Y)

def chain : CompletedFiltration.Chain X.gr Y.gr where
  f := f.alg.toLinearMap
  graded := f.graded
  comm := f.comm

abbrev goodMap := CompletedFiltration.truncMap f.chain

def even : X.even →ₐ[k] Y.even :=
  ((f.alg.comp X.even.val).codRestrict Y.even (fun a => f.goodMap.graded a.property))

def odd : X.odd →ₗ[k] Y.odd :=
  (f.alg.toLinearMap.comp X.odd.subtype).codRestrict Y.odd (fun a => f.goodMap.graded a.property)

def deep : X.deep →ₗ[k] Y.deep :=
  (f.alg.toLinearMap.comp X.deep.subtype).codRestrict Y.deep (fun a => f.goodMap.graded a.property)

/-- The two negative components come from the actual good truncation. -/
def fragment : X.fragment.Map Y.fragment where
  even := f.even
  odd := f.odd
  deep := f.deep
  chain₁ a := Subtype.ext (f.comm a.val).symm
  chain₂ a := Subtype.ext (f.comm a.val).symm
  left a u := Subtype.ext (f.alg.map_mul a.val u.val)
  right a u := Subtype.ext (f.alg.map_mul u.val a.val)
  left₂ a u := Subtype.ext (f.alg.map_mul a.val u.val)
  right₂ a u := Subtype.ext (f.alg.map_mul u.val a.val)
  product a b := Subtype.ext (f.alg.map_mul a.val b.val)

theorem good_quasi (h : CompletedFiltration.QuasiIso f.chain) :
    CompletedFiltration.QuasiIso f.goodMap := h.truncate

end Arrow
end HigherReconstruction.GoodDGCut
end

noncomputable section
namespace HigherReconstruction.GoodDGCut

open TwoTerm

namespace Model

variable {k R : Type*} [Field k] [Ring R] [Algebra k R] (X : Model k R)


abbrev win := CompletedFiltration.whole X.gr
abbrev rawZ (n : ℤ) := X.win.Z n
abbrev rawH (n : ℤ) := X.win.H n

theorem rawZ_closed {n : ℤ} (z : X.rawZ n) : X.gr.d z.val = 0 :=
  (Submodule.mem_bot k).mp z.property.2.2

theorem bd_raw {n : ℤ} (z : X.rawZ n) :
    z ∈ X.win.Bd n ↔ ∃ x, x ∈ X.gr.C (n-1) ∧ X.gr.d x = z.val := by
  constructor
  · rintro ⟨x,hx,_,h⟩
    exact ⟨x,hx,(sub_eq_zero.mp ((Submodule.mem_bot k).mp h)).symm⟩
  · rintro ⟨x,hx,he⟩
    refine ⟨x,hx,Submodule.mem_top,?_⟩
    change z.val - X.gr.d x ∈ (⊥ : Submodule k R)
    rw [he,sub_self]
    exact Submodule.zero_mem _

def z₀ : X.rawZ 0 ≃ₗ[k] X.even where
  toFun a := ⟨a.val,(CompletedFiltration.truncate_zero X.gr).ge ⟨a.property.1,X.rawZ_closed a⟩⟩
  invFun a := ⟨a.val,CompletedFiltration.truncate_le X.gr 0 a.property,Submodule.mem_top,
    (Submodule.mem_bot k).mpr (X.d_cut_zero a.val a.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section LinearQuot

variable {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  (p : Submodule k M) (f : M →ₗ[k] N)
  (onto : Function.Surjective f) (ker_f : ∀ u, f u = 0 ↔ u ∈ p)

/-- Coordinate change between genuine quotients, not an assigned
cohomology isomorphism. -/
def linQuot : (M ⧸ p) ≃ₗ[k] N := by
  let lift := p.liftQ f (fun u hu => (ker_f u).mpr hu)
  have hb : Function.Bijective lift := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      obtain ⟨u,rfl⟩ := p.mkQ_surjective v
      change f u = 0 at hv
      exact (Submodule.Quotient.mk_eq_zero p).mpr ((ker_f u).mp hv)
    · intro z
      obtain ⟨u,rfl⟩ := onto z
      exact ⟨p.mkQ u,rfl⟩
  exact LinearEquiv.ofBijective lift hb

theorem linQuot_mk (z : M) : linQuot p f onto ker_f (p.mkQ z) = f z := rfl

end LinearQuot

theorem h0_exact (z : X.rawZ 0) :
    X.fragment.q (X.z₀ z) = 0 ↔ z ∈ X.win.Bd 0 := by
  rw [X.fragment.q_zero, X.bd_raw]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a.val,CompletedFiltration.truncate_le X.gr (-1) a.property,congrArg Subtype.val ha⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨⟨a,(CompletedFiltration.truncate_neg X.gr (by decide : (-1:ℤ)<0)).ge ha⟩,
      Subtype.ext he⟩

/-- H⁰ of the original dg complex is computed by the quotient of the
actual zero-cycle algebra by its degree −1 boundaries. -/
def h0Coord : X.rawH 0 ≃ₗ[k] X.fragment.H0 :=
  linQuot (X.win.Bd 0) (X.fragment.q.toLinearMap.comp X.z₀.toLinearMap)
    (X.fragment.q_surjective.comp X.z₀.surjective) X.h0_exact

theorem h0Coord_mk (z : X.rawZ 0) :
    X.h0Coord ((X.win.Bd 0).mkQ z) = X.fragment.q (X.z₀ z) := rfl

/-- The product on H⁰ is specifically the product from the ambient dg
algebra, represented by a product of zero cycles. -/
theorem h0Coord_product (z w : X.rawZ 0) :
    X.h0Coord ((X.win.Bd 0).mkQ (X.z₀.symm (X.z₀ z * X.z₀ w))) =
      X.h0Coord ((X.win.Bd 0).mkQ z) * X.h0Coord ((X.win.Bd 0).mkQ w) := by
  rw [X.h0Coord_mk,X.z₀.apply_symm_apply, map_mul, X.h0Coord_mk, X.h0Coord_mk]

end Model
end HigherReconstruction.GoodDGCut
end

noncomputable section
namespace HigherReconstruction.GoodDGCut

open TwoTerm

namespace Model

variable {k R : Type*} [Field k] [Ring R] [Algebra k R] (X : Model k R)


def zMinus : X.rawZ (-1) ≃ₗ[k] X.fragment.Z where
  toFun a :=
    let u : X.odd := ⟨a.val, (CompletedFiltration.truncate_neg X.gr (by decide : (-1:ℤ)<0)).ge a.property.1⟩
    ⟨u,Subtype.ext (X.rawZ_closed a)⟩
  invFun u := ⟨u.val.val, CompletedFiltration.truncate_le X.gr (-1) u.val.property,
    Submodule.mem_top,(Submodule.mem_bot k).mpr (congrArg Subtype.val u.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hminus_exact (z : X.rawZ (-1)) :
    X.fragment.classOf (X.zMinus z) = 0 ↔ z ∈ X.win.Bd (-1) := by
  rw [X.fragment.class_zero, X.bd_raw]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a.val,CompletedFiltration.truncate_le X.gr (-2) a.property,
      congrArg (fun u : X.fragment.Z => u.val.val) ha⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨⟨a,(CompletedFiltration.truncate_neg X.gr (by decide : (-2:ℤ)<0)).ge ha⟩,
      Subtype.ext (Subtype.ext he)⟩

def hMinusCoord : X.rawH (-1) ≃ₗ[k] X.fragment.Hminus :=
  linQuot (X.win.Bd (-1)) (X.fragment.classOf.comp X.zMinus.toLinearMap)
    (X.fragment.class_surjective.comp X.zMinus.surjective) X.hminus_exact

theorem hMinusCoord_mk (z : X.rawZ (-1)) :
    X.hMinusCoord ((X.win.Bd (-1)).mkQ z) = X.fragment.classOf (X.zMinus z) := rfl

/-- H⁻¹ is retained by good truncation and coincides with the actual
kernel of the degree −1 map of P₁. -/
def kernelCoord : X.rawH (-1) ≃ₗ[k] LinearMap.ker X.fragment.bd :=
  X.hMinusCoord.trans X.fragment.identify

theorem kernelCoord_mk (z : X.rawZ (-1)) :
    (X.kernelCoord ((X.win.Bd (-1)).mkQ z)).val = X.fragment.π (X.zMinus z).val := rfl

end Model
end HigherReconstruction.GoodDGCut
end

noncomputable section
namespace HigherReconstruction.GoodDGCut

open TwoTerm

namespace Arrow

open PeifferBridge FixedPhi

variable {k R S : Type*} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  {X : Model k R} {Y : Model k S} (f : Arrow X Y)

abbrev onRaw (n : ℤ) : X.rawH n →ₗ[k] Y.rawH n :=
  (CompletedFiltration.wholeMap f.chain).onH n

/-- H⁰ of the strict model agrees with the actual original chain
map on zero cohomology, counted on cycle representatives. -/
theorem natural₀ (q : X.rawH 0) :
    Y.h0Coord (f.onRaw 0 q) = f.fragment.onH0 (X.h0Coord q) := by
  obtain ⟨z,rfl⟩ := (X.win.Bd 0).mkQ_surjective q
  change Y.h0Coord ((CompletedFiltration.wholeMap f.chain).onH 0 (Submodule.Quotient.mk z)) = _
  rw [CompletedFiltration.Compatible.onH_mk]
  exact congrArg Y.fragment.q (Subtype.ext rfl)

/-- The retained negative cohomology arrow is also the actual one. -/
theorem naturalMinus (q : X.rawH (-1)) :
    Y.hMinusCoord (f.onRaw (-1) q) = f.fragment.onHminus (X.hMinusCoord q) := by
  obtain ⟨z,rfl⟩ := (X.win.Bd (-1)).mkQ_surjective q
  change Y.hMinusCoord ((CompletedFiltration.wholeMap f.chain).onH (-1)
    (Submodule.Quotient.mk z)) = _
  rw [CompletedFiltration.Compatible.onH_mk]
  exact congrArg Y.fragment.classOf (Subtype.ext (Subtype.ext rfl))

theorem naturalKernel (q : X.rawH (-1)) :
    Y.kernelCoord (f.onRaw (-1) q) = f.fragment.strict.onKernel (X.kernelCoord q) := by
  change Y.fragment.identify (Y.hMinusCoord (f.onRaw (-1) q)) =
    f.fragment.strict.onKernel (X.fragment.identify (X.hMinusCoord q))
  rw [f.naturalMinus, f.fragment.natural]

/-- Conjugating an actual cohomology map by two coordinate isomorphisms
preserves bijectivity; no quotient representative is chosen. -/
theorem bij_of_coordinates {A B C D : Type*} (i : A ≃ C) (j : B ≃ D)
    (g : A → B) (h : C → D) (eq : ∀ u, j (g u) = h (i u))
    (bg : Function.Bijective g) : Function.Bijective h := by
  have he : h = fun v => j (g (i.symm v)) := by
    funext v
    rw [eq, i.apply_symm_apply]
  rw [he]
  exact j.bijective.comp (bg.comp i.symm.bijective)

theorem h0_bijective (h : CompletedFiltration.QuasiIso f.chain) :
    Function.Bijective f.fragment.onH0 :=
  bij_of_coordinates X.h0Coord.toEquiv Y.h0Coord.toEquiv _ _ f.natural₀ (h 0)

theorem kernel_bijective (h : Function.Bijective (f.onRaw (-1))) :
    Function.Bijective f.fragment.strict.onKernel :=
  bij_of_coordinates X.kernelCoord.toEquiv Y.kernelCoord.toEquiv _ _ f.naturalKernel h

/-- A specified φ agrees on the two-term model if it agrees on the
measured H⁰ arrow of the original dg map. No φ is re-selected. -/
theorem over_fixed {φ : X.fragment.H0 ≃ₐ[k] Y.fragment.H0}
    (hφ : ∀ q, Y.h0Coord (f.onRaw 0 q) = φ (X.h0Coord q)) :
    f.fragment.strict.Over φ := by
  intro a
  obtain ⟨z,hz⟩ := X.h0Coord.surjective (X.fragment.q a)
  have h := (f.natural₀ z).symm.trans (hφ z)
  rw [hz] at h
  exact h

variable {C D M N : Type*} [CommRing C] [CommRing D]
  [AddCommGroup M] [Module k M] [Module C M] [SMulCommClass C k M]
  [AddCommGroup N] [Module k N] [Module D N] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C X.fragment.H0 M} {b : FixedPhi.Actions k D Y.fragment.H0 N}
  {u : X.fragment.extension.Choice} {v : Y.fragment.extension.Choice}
  (cx : Coefficients X.fragment.extension u a) (cy : Coefficients Y.fragment.extension v b)

omit [SMulCommClass C k M] [SMulCommClass D k N] in
theorem coefficient_bijective (h : Function.Bijective (f.onRaw (-1))) :
    Function.Bijective (f.fragment.strict.onCoeff cx cy) :=
  cy.e.bijective.comp ((f.kernel_bijective h).comp cx.e.symm.bijective)

/-- Transport to the checked minimal first models, at the prescribed
φ, using just the graded algebra arrow and the actual cohomology. -/
def fixedFirst (h : Function.Bijective (f.onRaw (-1)))
    {φ : X.fragment.H0 ≃ₐ[k] Y.fragment.H0}
    (hφ : ∀ q, Y.h0Coord (f.onRaw 0 q) = φ (X.h0Coord q)) :
    FirstIso (TwoTerm.minimal cx u) (TwoTerm.minimal cy v) :=
  f.fragment.strict.canonicalEdge cx cy (f.over_fixed hφ)
    (f.coefficient_bijective cx cy h) u v

theorem fixedFirst_h0 (h : Function.Bijective (f.onRaw (-1)))
    {φ : X.fragment.H0 ≃ₐ[k] Y.fragment.H0}
    (hφ : ∀ q, Y.h0Coord (f.onRaw 0 q) = φ (X.h0Coord q)) :
    (f.fixedFirst cx cy h hφ).h0 = φ := rfl

end Arrow
end HigherReconstruction.GoodDGCut
end

#print axioms HigherReconstruction.GoodDGCut.Model.d_one
#print axioms HigherReconstruction.GoodDGCut.Model.cut_mul
#print axioms HigherReconstruction.GoodDGCut.Model.fragment
#print axioms HigherReconstruction.GoodDGCut.Arrow.fragment
#print axioms HigherReconstruction.GoodDGCut.Arrow.good_quasi
#print axioms HigherReconstruction.GoodDGCut.Model.h0Coord
#print axioms HigherReconstruction.GoodDGCut.Model.h0Coord_product
#print axioms HigherReconstruction.GoodDGCut.Model.hMinusCoord
#print axioms HigherReconstruction.GoodDGCut.Model.kernelCoord
#print axioms HigherReconstruction.GoodDGCut.Arrow.natural₀
#print axioms HigherReconstruction.GoodDGCut.Arrow.naturalMinus
#print axioms HigherReconstruction.GoodDGCut.Arrow.naturalKernel
#print axioms HigherReconstruction.GoodDGCut.Arrow.h0_bijective
#print axioms HigherReconstruction.GoodDGCut.Arrow.kernel_bijective
#print axioms HigherReconstruction.GoodDGCut.Arrow.over_fixed
#print axioms HigherReconstruction.GoodDGCut.Arrow.fixedFirst
#print axioms HigherReconstruction.GoodDGCut.Arrow.fixedFirst_h0

