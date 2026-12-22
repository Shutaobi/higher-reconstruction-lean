import HigherReconstruction.PeifferPassage

/-!
# First Postnikov section of a connective dg algebra

Only the fragment in degrees 0, −1, −2 is needed. In particular the
Peiffer relation is **not** a premise: it follows by killing the
differential of an actual product of two degree −1 elements. The quotients
and their cohomology maps are constructed below, not postulated.
-/

noncomputable section
namespace HigherReconstruction.TwoTerm

open PeifferLinear

/-- The top three terms of a nonpositively graded dg algebra.
We record just the multiplication and differential laws used by P₁.
Products of lower total degree are immaterial. -/
structure Fragment (k Λ U V : Type*) [Field k] [Ring Λ] [Algebra k Λ]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] where
  act : Actions Λ U
  scalar : BalancedModel.Scalars k act
  d₁ : U →ₗ[k] Λ
  d₂ : V →ₗ[k] U
  L₂ : Λ →ₗ[k] V →ₗ[k] V
  R₂ : Λ →ₗ[k] V →ₗ[k] V
  product : U →ₗ[k] U →ₗ[k] V
  dd : ∀ v, d₁ (d₂ v) = 0
  left₁ : ∀ z u, d₁ (act.L z u) = z * d₁ u
  right₁ : ∀ z u, d₁ (act.R z u) = d₁ u * z
  left₂ : ∀ z v, d₂ (L₂ z v) = act.L z (d₂ v)
  right₂ : ∀ z v, d₂ (R₂ z v) = act.R z (d₂ v)
  leibniz : ∀ u v, d₂ (product u v) = act.L (d₁ u) v - act.R (d₁ v) u

namespace Fragment

variable {k Λ U V : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  (X : Fragment k Λ U V)

/-- The image in degree zero is a two-sided ideal by the mixed Leibniz rules. -/
def boundaries : Ideal Λ where
  carrier := {z | ∃ u, X.d₁ u = z}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, map_add _ _ _⟩
  smul_mem' := by
    rintro z _ ⟨u, rfl⟩
    exact ⟨X.act.L z u, X.left₁ _ _⟩

instance twoSided : X.boundaries.IsTwoSided where
  mul_mem_of_left := by
    rintro _ z ⟨u, rfl⟩
    exact ⟨X.act.R z u, X.right₁ _ _⟩

abbrev H0 := Λ ⧸ X.boundaries
abbrev D := U ⧸ LinearMap.range X.d₂

def q : Λ →ₐ[k] X.H0 := Ideal.Quotient.mkₐ k X.boundaries
def π : U →ₗ[k] X.D := (LinearMap.range X.d₂).mkQ

theorem q_surjective : Function.Surjective X.q := Ideal.Quotient.mkₐ_surjective _ _
theorem π_surjective : Function.Surjective X.π := Submodule.mkQ_surjective _

theorem q_zero (z : Λ) : X.q z = 0 ↔ z ∈ LinearMap.range X.d₁ :=
  Ideal.Quotient.eq_zero_iff_mem (I := X.boundaries)

theorem π_zero (u : U) : X.π u = 0 ↔ u ∈ LinearMap.range X.d₂ :=
  Submodule.Quotient.mk_eq_zero _

theorem π_d₂ (v : V) : X.π (X.d₂ v) = 0 := (X.π_zero _).mpr ⟨v, rfl⟩

def bd : X.D →ₗ[k] Λ :=
  (LinearMap.range X.d₂).liftQ X.d₁ (by
    rintro _ ⟨v, rfl⟩
    exact X.dd v)

theorem bd_π (u : U) : X.bd (X.π u) = X.d₁ u := rfl

theorem exactAt (z : Λ) : X.q z = 0 ↔ z ∈ LinearMap.range X.bd := by
  rw [q_zero]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨X.π u, rfl⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := X.π_surjective u
    exact ⟨v, rfl⟩

def left (z : Λ) : U →ₗ[k] U where
  toFun := X.act.L z
  map_add' := map_add _
  map_smul' r u := by
    change X.act.L z (r • u) = r • X.act.L z u
    rw [← X.scalar.left r u, ← X.scalar.left r (X.act.L z u), X.act.ll, X.act.ll,
      Algebra.commutes]

def right (z : Λ) : U →ₗ[k] U where
  toFun := X.act.R z
  map_add' := map_add _
  map_smul' r u := by
    change X.act.R z (r • u) = r • X.act.R z u
    rw [← X.scalar.right r u, ← X.scalar.right r (X.act.R z u), X.act.rr, X.act.rr,
      Algebra.commutes]

def lbar (z : Λ) : X.D →ₗ[k] X.D :=
  (LinearMap.range X.d₂).mapQ (LinearMap.range X.d₂) (X.left z) (by
    rintro _ ⟨v, rfl⟩
    exact ⟨X.L₂ z v, X.left₂ _ _⟩)

def rbar (z : Λ) : X.D →ₗ[k] X.D :=
  (LinearMap.range X.d₂).mapQ (LinearMap.range X.d₂) (X.right z) (by
    rintro _ ⟨v, rfl⟩
    exact ⟨X.R₂ z v, X.right₂ _ _⟩)

theorem lbar_π (z : Λ) (u : U) : X.lbar z (X.π u) = X.π (X.act.L z u) := rfl
theorem rbar_π (z : Λ) (u : U) : X.rbar z (X.π u) = X.π (X.act.R z u) := rfl

def quotientAction : Actions Λ X.D where
  L :=
    { toFun := fun a => (X.lbar a).toAddMonoidHom
      map_zero' := by
        apply AddMonoidHom.ext
        intro w
        obtain ⟨u, rfl⟩ := X.π_surjective w
        change X.π (X.act.L 0 u) = 0
        rw [map_zero, AddMonoidHom.zero_apply, map_zero]
      map_add' := by
        intro a b
        apply AddMonoidHom.ext
        intro w
        obtain ⟨u, rfl⟩ := X.π_surjective w
        change X.π (X.act.L (a + b) u) = X.π (X.act.L a u) + X.π (X.act.L b u)
        rw [map_add, AddMonoidHom.add_apply, map_add] }
  R :=
    { toFun := fun a => (X.rbar a).toAddMonoidHom
      map_zero' := by
        apply AddMonoidHom.ext
        intro w
        obtain ⟨u, rfl⟩ := X.π_surjective w
        change X.π (X.act.R 0 u) = 0
        rw [map_zero, AddMonoidHom.zero_apply, map_zero]
      map_add' := by
        intro a b
        apply AddMonoidHom.ext
        intro w
        obtain ⟨u, rfl⟩ := X.π_surjective w
        change X.π (X.act.R (a + b) u) = X.π (X.act.R a u) + X.π (X.act.R b u)
        rw [map_add, AddMonoidHom.add_apply, map_add] }
  ll a b w := by
    obtain ⟨u, rfl⟩ := X.π_surjective w
    exact congrArg X.π (X.act.ll a b u)
  rr a b w := by
    obtain ⟨u, rfl⟩ := X.π_surjective w
    exact congrArg X.π (X.act.rr a b u)
  lr a b w := by
    obtain ⟨u, rfl⟩ := X.π_surjective w
    exact congrArg X.π (X.act.lr a b u)

theorem quotientScalars : BalancedModel.Scalars k X.quotientAction where
  left r w := by
    obtain ⟨u, rfl⟩ := X.π_surjective w
    change X.π (X.act.L (algebraMap k Λ r) u) = r • X.π u
    rw [X.scalar.left, map_smul]
  right r w := by
    obtain ⟨u, rfl⟩ := X.π_surjective w
    change X.π (X.act.R (algebraMap k Λ r) u) = r • X.π u
    rw [X.scalar.right, map_smul]

/-- The Peiffer identity is exactly the projection of the signed
Leibniz rule on degree (−1,−1). -/
theorem peiffer (u v : X.D) :
    X.quotientAction.L (X.bd u) v = X.quotientAction.R (X.bd v) u := by
  obtain ⟨a, rfl⟩ := X.π_surjective u
  obtain ⟨b, rfl⟩ := X.π_surjective v
  have h := X.π_d₂ (X.product a b)
  rw [X.leibniz, map_sub] at h
  exact sub_eq_zero.mp h

/-- The two-term crossed extension, including its actual cokernel.
No split, coefficient coordinates, or cohomology labels are required. -/
def extension : Extension k X.H0 Λ X.D where
  bd := X.bd
  q := X.q
  onto := X.q_surjective
  exactAt := X.exactAt
  act := X.quotientAction
  leftOne u := by simpa only [map_one, one_smul] using X.quotientScalars.left 1 u
  rightOne u := by simpa only [map_one, one_smul] using X.quotientScalars.right 1 u
  L_smul c z u := map_smul (X.lbar z) c u
  R_smul c z u := map_smul (X.rbar z) c u
  smul_L c z u := by
    rw [Algebra.smul_def, ← X.quotientScalars.left c (X.quotientAction.L z u),
      X.quotientAction.ll]
  smul_R c z u := by
    rw [Algebra.smul_def, ← X.quotientScalars.right c (X.quotientAction.R z u),
      X.quotientAction.rr, Algebra.commutes]
  left z w := by
    obtain ⟨u, rfl⟩ := X.π_surjective w
    exact X.left₁ z u
  right z w := by
    obtain ⟨u, rfl⟩ := X.π_surjective w
    exact X.right₁ z u
  peiffer := X.peiffer

/-- Negative-degree cohomology of the original fragment, computed before
the passage to the quotient. -/
abbrev Z := LinearMap.ker X.d₁

def intoCycles : V →ₗ[k] X.Z :=
  X.d₂.codRestrict X.Z (fun v => X.dd v)

abbrev Hminus := X.Z ⧸ LinearMap.range X.intoCycles

def classOf : X.Z →ₗ[k] X.Hminus := (LinearMap.range X.intoCycles).mkQ

theorem class_surjective : Function.Surjective X.classOf := Submodule.mkQ_surjective _

theorem class_zero (u : X.Z) : X.classOf u = 0 ↔ u ∈ LinearMap.range X.intoCycles :=
  Submodule.Quotient.mk_eq_zero _

def projectCycles : X.Z →ₗ[k] LinearMap.ker X.bd :=
  (X.π.comp X.Z.subtype).codRestrict (LinearMap.ker X.bd) (fun u => u.property)

def projectH : X.Hminus →ₗ[k] LinearMap.ker X.bd :=
  (LinearMap.range X.intoCycles).liftQ X.projectCycles (by
    rintro _ ⟨v, rfl⟩
    apply Subtype.ext
    exact X.π_d₂ v)

theorem projectH_val (u : X.Z) : (X.projectH (X.classOf u)).val = X.π u.val := rfl

theorem projectH_bijective : Function.Bijective X.projectH := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z h
    obtain ⟨u, rfl⟩ := X.class_surjective z
    have hu : X.π u.val = 0 := congrArg Subtype.val h
    obtain ⟨v, hv⟩ := (X.π_zero _).mp hu
    exact (X.class_zero u).mpr ⟨v, Subtype.ext hv⟩
  · rintro ⟨w, hw⟩
    obtain ⟨u, rfl⟩ := X.π_surjective w
    exact ⟨X.classOf ⟨u, hw⟩, rfl⟩

/-- The canonical projection of complexes induces an isomorphism on H⁻¹. -/
def identify : X.Hminus ≃ₗ[k] LinearMap.ker X.bd :=
  LinearEquiv.ofBijective X.projectH X.projectH_bijective

theorem identify_val (u : X.Z) : (X.identify (X.classOf u)).val = X.π u.val := rfl

variable {Γ W T : Type*} [Ring Γ] [Algebra k Γ]
  [AddCommGroup W] [Module k W] [AddCommGroup T] [Module k T]
  (Y : Fragment k Γ W T)

/-- A degreewise algebra map on the parts present in a fragment.
The last three product laws are part of being an actual dg map in those
degrees, though descent of the top two terms only uses the first four laws. -/
structure Map where
  even : Λ →ₐ[k] Γ
  odd : U →ₗ[k] W
  deep : V →ₗ[k] T
  chain₁ : ∀ u, Y.d₁ (odd u) = even (X.d₁ u)
  chain₂ : ∀ v, Y.d₂ (deep v) = odd (X.d₂ v)
  left : ∀ z u, odd (X.act.L z u) = Y.act.L (even z) (odd u)
  right : ∀ z u, odd (X.act.R z u) = Y.act.R (even z) (odd u)
  left₂ : ∀ z v, deep (X.L₂ z v) = Y.L₂ (even z) (deep v)
  right₂ : ∀ z v, deep (X.R₂ z v) = Y.R₂ (even z) (deep v)
  product : ∀ u v, deep (X.product u v) = Y.product (odd u) (odd v)

namespace Map

variable {X Y} (f : X.Map Y)

def onH0 : X.H0 →ₐ[k] Y.H0 :=
  Ideal.Quotient.liftₐ X.boundaries (Y.q.comp f.even) (by
    rintro _ ⟨u, rfl⟩
    exact (Y.q_zero _).mpr ⟨f.odd u, f.chain₁ u⟩)

theorem onH0_q (x : Λ) : f.onH0 (X.q x) = Y.q (f.even x) := rfl

def onD : X.D →ₗ[k] Y.D :=
  (LinearMap.range X.d₂).mapQ (LinearMap.range Y.d₂) f.odd (by
    rintro _ ⟨v, rfl⟩
    exact ⟨f.deep v, f.chain₂ v⟩)

theorem onD_π (u : U) : f.onD (X.π u) = Y.π (f.odd u) := rfl

/-- The actual map of first Postnikov sections. -/
def strict : StrictMap X.extension Y.extension where
  even := f.even
  odd := f.onD
  chain w := by
    obtain ⟨u, rfl⟩ := X.π_surjective w
    exact f.chain₁ u
  left z w := by
    obtain ⟨u, rfl⟩ := X.π_surjective w
    exact congrArg Y.π (f.left z u)
  right z w := by
    obtain ⟨u, rfl⟩ := X.π_surjective w
    exact congrArg Y.π (f.right z u)

theorem over (h : Function.Bijective f.onH0) :
    f.strict.Over (AlgEquiv.ofBijective f.onH0 h) := fun _ => rfl

def cycles : X.Z →ₗ[k] Y.Z :=
  (f.odd.comp X.Z.subtype).codRestrict Y.Z (by
    intro u
    have hu : X.d₁ u.val = 0 := u.property
    change Y.d₁ (f.odd u.val) = 0
    rw [f.chain₁, hu, map_zero])

def onHminus : X.Hminus →ₗ[k] Y.Hminus :=
  (LinearMap.range X.intoCycles).mapQ (LinearMap.range Y.intoCycles) f.cycles (by
    rintro _ ⟨v, rfl⟩
    exact ⟨f.deep v, Subtype.ext (f.chain₂ v)⟩)

theorem onHminus_class (u : X.Z) :
    f.onHminus (X.classOf u) = Y.classOf (f.cycles u) := rfl

/-- Naturality on the original kernel-modulo-image cohomology group.
The arrow on the right is computed after truncation, the one on the left
before truncation. -/
theorem natural (x : X.Hminus) :
    Y.identify (f.onHminus x) = f.strict.onKernel (X.identify x) := by
  obtain ⟨u, rfl⟩ := X.class_surjective x
  rfl

theorem kernel_bijective (h : Function.Bijective f.onHminus) :
    Function.Bijective f.strict.onKernel := by
  let g := X.identify.symm.trans ((LinearEquiv.ofBijective f.onHminus h).trans Y.identify)
  have he : ⇑f.strict.onKernel = ⇑g := by
    funext x
    change f.strict.onKernel x = Y.identify (f.onHminus (X.identify.symm x))
    rw [f.natural, X.identify.apply_symm_apply]
  rw [he]
  exact g.bijective

end Map

section Functor

variable {Ω W' T' : Type*} [Ring Ω] [Algebra k Ω]
  [AddCommGroup W'] [Module k W'] [AddCommGroup T'] [Module k T']
  (Y' : Fragment k Ω W' T')

def identity : X.Map X where
  even := AlgHom.id k Λ
  odd := LinearMap.id
  deep := LinearMap.id
  chain₁ _ := rfl
  chain₂ _ := rfl
  left _ _ := rfl
  right _ _ := rfl
  left₂ _ _ := rfl
  right₂ _ _ := rfl
  product _ _ := rfl

theorem strict_identity (x : Λ × X.D) : X.identity.strict.mapPair x = x := by
  rcases x with ⟨z,w⟩
  obtain ⟨u,rfl⟩ := X.π_surjective w
  rfl

namespace Map

variable {X Y Y'} (g : Y.Map Y') (f : X.Map Y)

def comp : X.Map Y' where
  even := g.even.comp f.even
  odd := g.odd.comp f.odd
  deep := g.deep.comp f.deep
  chain₁ u := (g.chain₁ _).trans (congrArg g.even (f.chain₁ u))
  chain₂ v := (g.chain₂ _).trans (congrArg g.odd (f.chain₂ v))
  left z u := (congrArg g.odd (f.left z u)).trans (g.left _ _)
  right z u := (congrArg g.odd (f.right z u)).trans (g.right _ _)
  left₂ z v := (congrArg g.deep (f.left₂ z v)).trans (g.left₂ _ _)
  right₂ z v := (congrArg g.deep (f.right₂ z v)).trans (g.right₂ _ _)
  product u v := (congrArg g.deep (f.product u v)).trans (g.product _ _)

theorem strict_comp (x : Λ × X.D) :
    (g.comp f).strict.mapPair x = g.strict.mapPair (f.strict.mapPair x) := by
  rcases x with ⟨z,w⟩
  obtain ⟨u,rfl⟩ := X.π_surjective w
  rfl

end Map

variable {A : Type*} [Ring A] [Algebra k A] (B : Extension k A Γ W)

/-- Regard any two-term model as a three-term fragment with zero bottom term.
The Peiffer identity is precisely what is needed for the odd-odd Leibniz rule. -/
def two : Fragment k Γ W (⊥ : Submodule k W) where
  act := B.act
  scalar :=
    { left := by
        intro r u
        rw [show algebraMap k Γ r = r • (1 : Γ) by rw [Algebra.smul_def, mul_one],
          B.smul_L, B.leftOne]
      right := by
        intro r u
        rw [show algebraMap k Γ r = r • (1 : Γ) by rw [Algebra.smul_def, mul_one],
          B.smul_R, B.rightOne] }
  d₁ := B.bd
  d₂ := 0
  L₂ := 0
  R₂ := 0
  product := 0
  dd _ := map_zero _
  left₁ := B.left
  right₁ := B.right
  left₂ z _ := (map_zero (B.act.L z)).symm
  right₂ z _ := (map_zero (B.act.R z)).symm
  leibniz u v := (sub_eq_zero.mpr (B.peiffer u v)).symm

/-- The canonical dg projection, with zero map in degree −2. -/
def project : X.Map (two X.extension) where
  even := AlgHom.id k Λ
  odd := X.π
  deep := 0
  chain₁ _ := rfl
  chain₂ v := (X.π_d₂ v).symm
  left _ _ := rfl
  right _ _ := rfl
  left₂ _ _ := rfl
  right₂ _ _ := rfl
  product _ _ := rfl

/-- Forget the unlabelled cokernel coordinate, keeping all the components
of a strict arrow between two-term dg algebras. -/
def twoMap {A₀ : Type*} [Ring A₀] [Algebra k A₀]
    {B₀ : Extension k A₀ Λ U} {B : Extension k A Γ W}
    (f : StrictMap B₀ B) : (two B₀).Map (two B) where
  even := f.even
  odd := f.odd
  deep := 0
  chain₁ := f.chain
  chain₂ _ := (map_zero f.odd).symm
  left := f.left
  right := f.right
  left₂ _ _ := rfl
  right₂ _ _ := rfl
  product _ _ := rfl

namespace Map

variable {X Y}

theorem ext {f g : X.Map Y} (a : f.even = g.even) (b : f.odd = g.odd)
    (c : f.deep = g.deep) : f = g := by
  cases f
  cases g
  congr

/-- Naturality of the truncation projection as an equality of strict maps
on the fragment, not just their maps on cohomology. -/
theorem project_natural (f : X.Map Y) :
    (twoMap f.strict).comp X.project = Y.project.comp f := by
  apply ext
  · rfl
  · rfl
  · exact Subsingleton.elim _ _

variable {A : Type*} [Ring A] [Algebra k A] {B : Extension k A Γ W}
  (f : X.Map (two B))

def liftOdd : X.D →ₗ[k] W :=
  (LinearMap.range X.d₂).liftQ f.odd (by
    rintro _ ⟨v, rfl⟩
    exact (f.chain₂ v).symm)

def factor : StrictMap X.extension B where
  even := f.even
  odd := f.liftOdd
  chain w := by
    obtain ⟨u, rfl⟩ := X.π_surjective w
    exact f.chain₁ u
  left z w := by
    obtain ⟨u, rfl⟩ := X.π_surjective w
    exact f.left z u
  right z w := by
    obtain ⟨u, rfl⟩ := X.π_surjective w
    exact f.right z u

theorem factor_spec : (twoMap f.factor).comp X.project = f := by
  apply ext
  · rfl
  · rfl
  · exact Subsingleton.elim _ _

/-- Ordinary universal property against every honest two-term dg algebra.
This is not a claim about a localized or derived adjunction. -/
theorem universal : ∃! g : StrictMap X.extension B,
    (twoMap g).comp X.project = f := by
  refine ⟨f.factor, f.factor_spec, ?_⟩
  intro g hg
  have h₀ : g.even = f.factor.even := congrArg Map.even hg
  have h₁ : g.odd = f.factor.odd := by
    apply LinearMap.ext
    intro w
    obtain ⟨u, rfl⟩ := X.π_surjective w
    exact LinearMap.congr_fun (congrArg Map.odd hg) u
  generalize f.factor = a at *
  cases g
  cases a
  congr

end Map

end Functor

/-- H⁰ for an arbitrary two-term arrow between these quotients, not
necessarily given together with a lift to degree −2. -/
def strictBase (f : StrictMap X.extension Y.extension) : X.H0 →ₐ[k] Y.H0 :=
  Ideal.Quotient.liftₐ X.boundaries (Y.q.comp f.even) (by
    rintro _ ⟨u, rfl⟩
    exact (Y.exactAt _).mpr ⟨f.odd (X.π u), f.chain _⟩)

theorem strictBase_q (f : StrictMap X.extension Y.extension) (z : Λ) :
    X.strictBase Y f (X.q z) = Y.q (f.even z) := rfl

theorem strictBase_map (f : X.Map Y) : X.strictBase Y f.strict = f.onH0 := by
  apply Ideal.Quotient.algHom_ext k
  rfl

/-- A family of fragments. The top cohomology and the raw arrows in
the first section are *defined* from the algebraic data. -/
structure Diagram (k I : Type*) [Field k] where
  even : I → Type*
  odd : I → Type*
  deep : I → Type*
  [evenRing : ∀ i, Ring (even i)]
  [evenAlg : ∀ i, Algebra k (even i)]
  [oddAdd : ∀ i, AddCommGroup (odd i)]
  [oddModule : ∀ i, Module k (odd i)]
  [deepAdd : ∀ i, AddCommGroup (deep i)]
  [deepModule : ∀ i, Module k (deep i)]
  obj : ∀ i, Fragment k (even i) (odd i) (deep i)

attribute [instance] Diagram.evenRing Diagram.evenAlg Diagram.oddAdd Diagram.oddModule
  Diagram.deepAdd Diagram.deepModule

namespace Diagram

open FixedPhi PeifferBridge

variable {k I : Type*} [Field k] (F : Diagram k I)

abbrev A (i : I) := (F.obj i).H0
abbrev P (i j : I) := StrictMap (F.obj i).extension (F.obj j).extension

variable {H : I → ℤ → Type*} [∀ i n, AddCommGroup (H i n)] [∀ i n, Module k (H i n)]
  (label : ∀ i, (F.obj i).Hminus ≃ₗ[k] H i (-1))

def fromKernel (i : I) : LinearMap.ker (F.obj i).bd ≃ₗ[k] H i (-1) :=
  (F.obj i).identify.symm.trans (label i)

def firstMinus (i j : I) (f : F.P i j) : H i (-1) →ₗ[k] H j (-1) :=
  (F.fromKernel label j).toLinearMap.comp
    (f.onKernel.comp (F.fromKernel label i).symm.toLinearMap)

/-- H⁰ and H⁻¹ for arbitrary raw two-term maps. Slots outside the retained
degrees are zero placeholders and never tested by FirstSection. -/
def sectionMaps : Maps k F.A H F.P where
  base i j := (F.obj i).strictBase (F.obj j)
  other i j f n _ :=
    if h : n = -1 then h.symm ▸ F.firstMinus label i j f else 0

theorem section_minus (i j : I) (f : F.P i j) :
    (F.sectionMaps label).other i j f (-1) (by decide) = F.firstMinus label i j f := by
  simp [sectionMaps]

variable {T : I → I → Type*}
  (top : ∀ i j, T i j → (F.obj i).Map (F.obj j))
  (lower : ∀ i j, T i j → ∀ n : ℤ, n ≠ 0 → n ≠ -1 → H i n →ₗ[k] H j n)

def originalMinus (i j : I) (f : T i j) : H i (-1) →ₗ[k] H j (-1) :=
  (label j).toLinearMap.comp ((top i j f).onHminus.comp (label i).symm.toLinearMap)

/-- The original connective arrows; the part below degree −1 can be
arbitrary for this calculation. In degree −1 we use the induced map
on ker d₁ / im d₂, computed *before* taking the two-term quotient. -/
def connective : Maps k F.A H T where
  base i j f := (top i j f).onH0
  other i j f n hn :=
    if h : n = -1 then h.symm ▸ F.originalMinus label top i j f else lower i j f n hn h

theorem connective_minus (i j : I) (f : T i j) :
    (F.connective label top lower).other i j f (-1) (by decide) =
      F.originalMinus label top i j f := by
  simp [connective]

theorem firstMinus_natural (i j : I) (f : T i j) :
    F.firstMinus label i j (top i j f).strict = F.originalMinus label top i j f := by
  apply LinearMap.ext
  intro u
  change label j ((F.obj j).identify.symm
      ((top i j f).strict.onKernel ((F.obj i).identify ((label i).symm u)))) =
    label j ((top i j f).onHminus ((label i).symm u))
  rw [← (top i j f).natural, LinearEquiv.symm_apply_apply]

/-- The P₁ trim of the passage is a theorem-level construction, not a
premise. Its two commutation laws come from the actual quotient maps. -/
def trim : Trim (F.connective label top lower) (F.sectionMaps label) (fun n => n = -1) where
  raw i j f := (top i j f).strict
  base_comm i j f := (F.obj i).strictBase_map (F.obj j) (top i j f)
  other_comm i j f n hn h := by
    subst n
    rw [F.section_minus, F.connective_minus]
    exact F.firstMinus_natural label top i j f

/-- Vertex labels only. The geometric identification with ω_A and its
central action, when desired, must be supplied here. No arrow compatibility
or comparison of ternaries is needed. -/
structure Coordinates where
  choice : ∀ i, (F.obj i).extension.Choice
  C : I → Type*
  M : I → Type*
  [comm : ∀ i, CommRing (C i)]
  [add : ∀ i, AddCommGroup (M i)]
  [scalar : ∀ i, Module k (M i)]
  [central : ∀ i, Module (C i) (M i)]
  [compat : ∀ i, SMulCommClass (C i) k (M i)]
  act : ∀ i, FixedPhi.Actions k (C i) (F.A i) (M i)
  coeff : ∀ i, Coefficients (F.obj i).extension (choice i) (act i)

attribute [instance] Coordinates.comm Coordinates.add Coordinates.scalar
  Coordinates.central Coordinates.compat

namespace Coordinates

variable {F} (c : F.Coordinates)
  {H : I → ℤ → Type*} [∀ i n, AddCommGroup (H i n)] [∀ i n, Module k (H i n)]
  (label : ∀ i, (F.obj i).Hminus ≃ₗ[k] H i (-1))

def family : Family k F.A where
  even := F.even
  odd i := (F.obj i).D
  evenRing := F.evenRing
  evenAlg := F.evenAlg
  oddAdd i := inferInstanceAs (AddCommGroup (F.obj i).D)
  oddModule i := inferInstanceAs (Module k (F.obj i).D)
  model i := (F.obj i).extension
  choice := c.choice
  C := c.C
  M := c.M
  comm := c.comm
  add := c.add
  scalar := c.scalar
  central := c.central
  compat := c.compat
  act := c.act
  coeff := c.coeff

/-- The model arrows are the strict maps themselves, and the two
compatibility equations of Family.Realization are now proved. -/
def realize : c.family.Realization (F.sectionMaps label) where
  label i := (c.coeff i).e.symm.trans (F.fromKernel label i)
  arrow _ _ f := f
  base _ _ _ _ := rfl
  coeff i j f u := by
    rw [F.section_minus]
    change F.fromKernel label j ((c.coeff j).e.symm
      ((c.coeff j).e (f.onKernel ((c.coeff i).e.symm u)))) =
      F.fromKernel label j (f.onKernel ((F.fromKernel label i).symm
        (F.fromKernel label i ((c.coeff i).e.symm u))))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

variable {T : I → I → Type*}
  (top : ∀ i j, T i j → (F.obj i).Map (F.obj j))
  (lower : ∀ i j, T i j → ∀ n : ℤ, n ≠ 0 → n ≠ -1 → H i n →ₗ[k] H j n)
  {E : I → I → Type*} {X Y : I} {Full First : Type*}
  {m : Maps k F.A H E} {ρ : Full → First}

/-- Starting at a connective diagram with its degreewise maps, only the
preceding τ≤0 step and global comparison data remain arguments. -/
def passage (coordinates : First ≃ c.family.first.Iso X Y)
    (unitData : UnitDiagram m X Y (fun g => (coordinates (ρ g)).h0))
    (nonpos : ∀ n : ℤ, 0 < n → Subsingleton (H X n))
    (cut : Trim m (F.connective label top lower) (fun n => n < 0)) :
    Passage m (F.connective label top lower) (F.sectionMaps label)
      c.family.first X Y ρ :=
  (c.realize label).passage coordinates unitData nonpos cut (F.trim label top lower)

end Coordinates

end Diagram
end Fragment
end HigherReconstruction.TwoTerm
end

#print axioms HigherReconstruction.TwoTerm.Fragment.exactAt
#print axioms HigherReconstruction.TwoTerm.Fragment.peiffer
#print axioms HigherReconstruction.TwoTerm.Fragment.extension
#print axioms HigherReconstruction.TwoTerm.Fragment.projectH_bijective
#print axioms HigherReconstruction.TwoTerm.Fragment.Map.strict
#print axioms HigherReconstruction.TwoTerm.Fragment.Map.natural
#print axioms HigherReconstruction.TwoTerm.Fragment.Map.kernel_bijective
#print axioms HigherReconstruction.TwoTerm.Fragment.strict_identity
#print axioms HigherReconstruction.TwoTerm.Fragment.Map.strict_comp
#print axioms HigherReconstruction.TwoTerm.Fragment.project
#print axioms HigherReconstruction.TwoTerm.Fragment.Map.project_natural
#print axioms HigherReconstruction.TwoTerm.Fragment.Map.universal
#print axioms HigherReconstruction.TwoTerm.Fragment.Diagram.firstMinus_natural
#print axioms HigherReconstruction.TwoTerm.Fragment.Diagram.trim
#print axioms HigherReconstruction.TwoTerm.Fragment.Diagram.Coordinates.realize
#print axioms HigherReconstruction.TwoTerm.Fragment.Diagram.Coordinates.passage

