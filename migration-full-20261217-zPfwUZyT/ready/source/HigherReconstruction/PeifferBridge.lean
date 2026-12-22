import HigherReconstruction.Peiffer
import HigherReconstruction.FixedPhiNormalization
import HigherReconstruction.FixedPhiSpine

/-!
# From the algebraic representative to the fixed-map criterion

The Peiffer calculation uses the full algebraic bar complex with coefficients
in ker ∂. The fixed-map criterion uses normalized cochains in coordinates M,
with a commuting auxiliary action of C. This bridge constructs a normalized
representative in the latter complex. Its only coefficient datum is a
k-linear isomorphism ker ∂ ≃ M respecting both quotient actions.

The final comparison with the geometric m₃ is deliberately an explicit
hypothesis, not a consequence of the word calculation or the choice of sign.
-/

noncomputable section

namespace HigherReconstruction.PeifferBridge

open PeifferLinear FixedPhi

variable {k A Λ D M C : Type*} [Field k] [Ring A] [Ring Λ]
  [AddCommGroup D] [AddCommGroup M] [CommRing C] [Algebra k A]
  [Algebra k Λ] [Module k D] [Module k M] [Module C M]

/-- The identification of coefficients, e.g. B ≃ ω_A in §5.2.
Only the restriction to ker ∂ is needed. The linear extension to D
used for convenient formulas below is constructed, not assumed. -/
structure Coefficients (X : Extension k A Λ D) (s : X.Choice)
    (a : FixedPhi.Actions k C A M) where
  e : LinearMap.ker X.bd ≃ₗ[k] M
  left : ∀ x b (hb : X.bd b = 0),
    e ⟨X.act.L (s.σ x) b, by rw [LinearMap.mem_ker, X.left, hb, mul_zero]⟩ =
      a.left x (e ⟨b, hb⟩)
  right : ∀ x b (hb : X.bd b = 0),
    e ⟨X.act.R (s.σ x) b, by rw [LinearMap.mem_ker, X.right, hb, zero_mul]⟩ =
      a.right (e ⟨b, hb⟩) x

namespace Coefficients

variable {X : Extension k A Λ D} {s : X.Choice} {a : FixedPhi.Actions k C A M}
  (p : Coefficients X s a)

/-- A bookkeeping device: every evaluation of this map below
is proved to occur on ker ∂, where it agrees with e. -/
def project : D →ₗ[k] M := Classical.choose p.e.toLinearMap.exists_extend

theorem project_kernel (b : D) (hb : X.bd b = 0) : p.project b = p.e ⟨b, hb⟩ :=
  LinearMap.congr_fun (Classical.choose_spec p.e.toLinearMap.exists_extend)
    (⟨b, hb⟩ : LinearMap.ker X.bd)

theorem project_left (x : A) (b : D) (hb : X.bd b = 0) :
    p.project (X.act.L (s.σ x) b) = a.left x (p.project b) := by
  rw [p.project_kernel _ (by rw [X.left, hb, mul_zero]), p.project_kernel b hb]
  exact p.left x b hb

theorem project_right (x : A) (b : D) (hb : X.bd b = 0) :
    p.project (X.act.R (s.σ x) b) = a.right (p.project b) x := by
  rw [p.project_kernel _ (by rw [X.right, hb, zero_mul]), p.project_kernel b hb]
  exact p.right x b hb

theorem injective_kernel (b c : D) (hb : X.bd b = 0) (hc : X.bd c = 0)
    (he : p.project b = p.project c) : b = c := by
  rw [p.project_kernel b hb, p.project_kernel c hc] at he
  exact congrArg Subtype.val (p.e.injective he)

/-- View a full B-valued bilinear cochain in M-coordinates. -/
def project2 (w : X.cochains2) : A →ₗ[k] A →ₗ[k] M :=
  LinearMap.mk₂ k (fun x y => p.project (w.val x y))
    (by intro x x' y; simp only [map_add, LinearMap.add_apply])
    (by intro r x y; simp only [map_smul, LinearMap.smul_apply])
    (by intro x y y'; simp only [map_add])
    (by intro r x y; simp only [map_smul])

theorem project_d2 (w : X.cochains2) (x y z : A) :
    d2 a.left a.right (fun i j => p.project2 w i j) x y z =
      p.project ((X.differential2 s w).val x y z) := by
  have hw : ∀ i j, X.bd (w.val i j) = 0 := w.property
  change d2 a.left a.right (fun i j => p.project (w.val i j)) x y z =
    p.project (gamma X.act s.σ (fun i j => w.val i j) x y z)
  simp only [d2, gamma, map_sub, map_add, p.project_left _ _ (hw _ _),
    p.project_right _ _ (hw _ _)]

/-- The same transport at degree 3 (no normalization hypothesis). -/
theorem project_closed (g : X.cycles3 s) (x y z w : A) :
    d3 a.left a.right (fun i j l => p.project (g.val i j l)) x y z w = 0 := by
  have hk : ∀ i j l, X.bd (g.val i j l) = 0 := g.property.1
  have h := congrArg p.project (g.property.2 x y z w)
  simp only [delta3, map_add, map_sub, p.project_left _ _ (hk _ _ _),
    p.project_right _ _ (hk _ _ _), map_zero] at h
  exact h

variable [SMulCommClass C k M]

/-- Normalized representative in the precise type used by FixedPhi. -/
def cycle (t : X.Choice) : a.cycles := by
  let g := X.representative s t
  refine ⟨fun x y z => p.project (g.val x y z), ?_⟩
  constructor
  · intro x x' y z; simp only [map_add, LinearMap.add_apply]
  · intro x y y' z; simp only [map_add, LinearMap.add_apply]
  · intro x y z z'; simp only [map_add]
  · intro r x y z; simp only [map_smul, LinearMap.smul_apply]
  · intro r x y z; simp only [map_smul, LinearMap.smul_apply]
  · intro r x y z; simp only [map_smul]
  · intro x y; exact (congrArg p.project (X.normalized s t x y).1).trans (map_zero _)
  · intro x y; exact (congrArg p.project (X.normalized s t x y).2.1).trans (map_zero _)
  · intro x y; exact (congrArg p.project (X.normalized s t x y).2.2).trans (map_zero _)
  · exact p.project_closed g

/-- The result depends only on the kernel isomorphism, not the auxiliary
extension outside ker ∂. -/
theorem cycle_formula (t : X.Choice) (x y z : A) :
    (p.cycle t).val x y z = p.e ⟨gamma X.act t.σ (fun i j => t.v i j) x y z,
      (X.representative s t).property.1 x y z⟩ :=
  p.project_kernel _ ((X.representative s t).property.1 x y z)

end Coefficients
end HigherReconstruction.PeifferBridge

namespace HigherReconstruction.PeifferBridge.Coefficients

open PeifferLinear FixedPhi

variable {k A Λ D M C : Type*} [Field k] [Ring A] [Ring Λ]
  [AddCommGroup D] [AddCommGroup M] [CommRing C] [Algebra k A]
  [Algebra k Λ] [Module k D] [Module k M] [Module C M]
  {X : Extension k A Λ D} {s : X.Choice} {a : FixedPhi.Actions k C A M}
  (p : Coefficients X s a)

def lift2 (f : A →ₗ[k] A →ₗ[k] M) : X.cochains2 := by
  let j := (LinearMap.ker X.bd).subtype.comp p.e.symm.toLinearMap
  refine ⟨LinearMap.mk₂ k (fun i l => j (f i l))
    (by intro x x' y; simp only [map_add, LinearMap.add_apply])
    (by intro r x y; simp only [map_smul, LinearMap.smul_apply])
    (by intro x y y'; simp only [map_add])
    (by intro r x y; simp only [map_smul]), ?_⟩
  intro i l
  exact (p.e.symm (f i l)).property

theorem project2_lift2 (f : A →ₗ[k] A →ₗ[k] M) : p.project2 (p.lift2 f) = f := by
  apply LinearMap.ext
  intro i
  apply LinearMap.ext
  intro j
  change p.project (p.e.symm (f i j)).val = f i j
  exact (p.project_kernel _ (p.e.symm (f i j)).property).trans (p.e.apply_symm_apply _)

variable [SMulCommClass C k M]

/-- For two cycles already normalized in M-coordinates, equality in the
normalized quotient is equivalent to equality in the full algebraic bar
quotient. In the nontrivial direction, the projected bilinear witness
is normalized by the explicit correction in FixedPhiNormalization. -/
theorem kappa_iff_bar (g h : X.cycles3 s) (x y : a.cycles)
    (hx : ∀ i j l, x.val i j l = p.project (g.val i j l))
    (hy : ∀ i j l, y.val i j l = p.project (h.val i j l)) :
    a.kappa x = a.kappa y ↔
      (Submodule.Quotient.mk g : X.HH3 s) = Submodule.Quotient.mk h := by
  rw [Submodule.Quotient.eq, a.kappa_eq_iff_boundary]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨p.lift2 f, ?_⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro i
    apply LinearMap.ext
    intro j
    apply LinearMap.ext
    intro l
    apply p.injective_kernel
    · exact (X.differential2 s (p.lift2 f)).property.1 i j l
    · exact (g-h).property.1 i j l
    · change p.project ((X.differential2 s (p.lift2 f)).val i j l) =
        p.project (g.val i j l - h.val i j l)
      rw [← p.project_d2, p.project2_lift2, hf, map_sub]
      exact congrArg₂ (· - ·) (hx i j l) (hy i j l)
  · rintro ⟨w, hw⟩
    refine ⟨p.project2 w, ?_⟩
    funext i j l
    rw [p.project_d2, hw]
    change p.project (g.val i j l - h.val i j l) = x.val i j l - y.val i j l
    rw [map_sub, hx, hy]

/-- This uses both the unnormalized class independence theorem and
normalization of the cochain implementing equality. -/
theorem kappa_independent (t u : X.Choice) :
    a.kappa (p.cycle t) = a.kappa (p.cycle u) :=
  (p.kappa_iff_bar (X.representative s t) (X.representative s u)
    (p.cycle t) (p.cycle u) (fun _ _ _ => rfl) (fun _ _ _ => rfl)).mpr
      (X.cls_independent s t u)

/-- A nonzero class cannot disappear on passing to the normalized coordinates. -/
theorem kappa_zero_iff (t : X.Choice) :
    a.kappa (p.cycle t) = 0 ↔ X.cls s t = 0 := by
  have h0 : a.kappa 0 = 0 := map_zero a.boundaries.mkQ
  have h0' : (Submodule.Quotient.mk (0 : X.cycles3 s) : X.HH3 s) = 0 :=
    map_zero (LinearMap.range (X.differential2 s)).mkQ
  have he := p.kappa_iff_bar (X.representative s t) 0 (p.cycle t) 0
    (fun _ _ _ => rfl) (fun _ _ _ => (map_zero p.project).symm)
  rw [h0, h0'] at he
  exact he

end HigherReconstruction.PeifferBridge.Coefficients

namespace HigherReconstruction.PeifferBridge

open PeifferLinear FixedPhi

namespace Coefficients

variable {k A Λ D M C : Type*} [Field k] [Ring A] [Ring Λ]
  [AddCommGroup D] [AddCommGroup M] [CommRing C] [Algebra k A]
  [Algebra k Λ] [Module k D] [Module k M] [Module C M] [SMulCommClass C k M]
  {X : Extension k A Λ D} {s : X.Choice} {a : FixedPhi.Actions k C A M}
  (p : Coefficients X s a)

/-- **External comparison input** (BKS, §5.4). It concerns the actual
transferred minimal model m, not an arbitrarily renamed representative.
Either suspension convention is allowed. The binary correction need not
initially be normalized. No equality of cyclic submodules is assumed. -/
structure Transfer (t : X.Choice) (m : a.cycles) where
  negative : Bool
  binary : A →ₗ[k] A →ₗ[k] M
  arity3 : d2 a.left a.right (fun i j => binary i j) =
    (p.cycle t).val - (if negative then -m.val else m.val)

theorem signed_class {t : X.Choice} {m : a.cycles}
    (h : p.Transfer t m) (u : X.Choice) :
    a.kappa (p.cycle u) = a.kappa m ∨ a.kappa (p.cycle u) = -a.kappa m := by
  rw [p.kappa_independent u t]
  have he := h.arity3
  cases hs : h.negative with
  | false =>
    left
    rw [hs] at he
    exact a.kappa_eq_of_boundary _ _ h.binary he
  | true =>
    right
    rw [hs] at he
    have hn : a.kappa (-m) = -a.kappa m := map_neg a.boundaries.mkQ m
    exact (a.kappa_eq_of_boundary (p.cycle t) (-m) h.binary he).trans hn

/-- The sign convention does not affect the invariant used by Theorem 5.3. -/
theorem cyclic_transfer {t : X.Choice} {m : a.cycles}
    (h : p.Transfer t m) (u : X.Choice) :
    cyclic C (a.kappa (p.cycle u)) = cyclic C (a.kappa m) := by
  rcases p.signed_class h u with hpos | hneg
  · rw [hpos]
  rw [hneg]
  ext y
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨-r, by rw [neg_smul, smul_neg]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨-r, by rw [neg_smul, smul_neg, neg_neg]⟩

end Coefficients

section Criterion

variable {k C D M N : Type*} [Field k] [CommRing C] [CommRing D]
  [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [Module C M] [Module D N] [SMulCommClass C k M] [SMulCommClass D k N]
  {I : Type*} {A : I → Type*} [∀ i, Ring (A i)] [∀ i, Algebra k (A i)]
  {E T P : I → I → Type*} {X Y : I}
  {Sections : ℕ → Type*} {Full S₁ S₂ : Type*} [DecidableEq S₁] [DecidableEq S₂]
  {a : FixedPhi.Actions k C (A X) M} {b : FixedPhi.Actions k D (A Y) N}
  {Λ₁ Λ₂ U₁ U₂ : Type*} [Ring Λ₁] [Ring Λ₂] [Algebra k Λ₁] [Algebra k Λ₂]
  [AddCommGroup U₁] [AddCommGroup U₂] [Module k U₁] [Module k U₂]
  {F : Extension k (A X) Λ₁ U₁} {G : Extension k (A Y) Λ₂ U₂}
  {s₁ t₁ : F.Choice} {s₂ t₂ : G.Choice}

/-- Use the two explicit crossed-extension representatives in place of
the transferred ternary products in the fixed-map criterion. The BKS
comparisons are requested only for one pair t₁,t₂ of computational choices.
The resulting criterion works for arbitrary choices u₁,u₂. -/
theorem fixedPhi_from_gamma [Finite (MaximalSpectrum D)]
    {O R ι : Type*} [CommRing O] [Ring R] [Algebra O R] [Module O N] [Fintype ι]
    (frame : DualFrame b O R ι)
    (st : Stages k A X Y E T P (Sections 1) Full)
    (depth : Spine.Postnikov k 1 Sections Full S₁ S₂ st.restrict)
    (cy₁ : ∀ f i j, Spine.CYPair k (i = j) ((depth.compare f).source.ext i j))
    (cy₂ : ∀ f i j, Spine.CYPair k (i = j) ((depth.compare f).target.ext i j))
    (x : a.cycles) (y : b.cycles)
    (coordinates : Sections 1 ≃ FirstIso x y)
    (compatible : ∀ f, (coordinates f).h0 = st.firstH0 f)
    (transport : ∀ φ : A X ≃ₐ[k] A Y, Change a b φ)
    (p : Coefficients F s₁ a) (q : Coefficients G s₂ b)
    (bks₁ : p.Transfer t₁ x) (bks₂ : q.Transfer t₂ y)
    (u₁ : F.Choice) (u₂ : G.Choice) :
    Spine.FixedCriterion (fun z : Zig E X Y => z.h0 st.read)
      (fun φ => (transport φ).transportEquiv)
      (cyclic C (a.kappa (p.cycle u₁))) (cyclic D (b.kappa (q.cycle u₂))) := by
  rw [p.cyclic_transfer bks₁, q.cyclic_transfer bks₂]
  exact fixedPhi_from_duality frame st depth cy₁ cy₂ x y coordinates compatible transport

end Criterion

end HigherReconstruction.PeifferBridge
end

/-! ## From the balanced presentation to the exact crossed extension

The ordinary quotient hypothesis below describes ΛeΛ by its finite sums.
It does not assume exactness of D → Λ → A, or a Peiffer identity. -/

namespace HigherReconstruction.BalancedModel

variable {k A Λ D : Type*} [CommRing k] [Ring A] [Ring Λ]
  [AddCommGroup D] [Algebra k A] [Algebra k Λ] [Module k D]
  {act : Actions Λ D} {bd : D →+ Λ} {e : Λ}
  (m : BalancedModel act bd e)

structure QuotientBy (q : Λ →ₐ[k] A) (e : Λ) : Prop where
  idem : e * e = e
  kills : q e = 0
  onto : Function.Surjective q
  sums : ∀ P : Λ → Prop, P 0 → (∀ x y, P (x * e * y)) →
    (∀ u v, P u → P v → P (u + v)) → ∀ z, q z = 0 → P z

variable {q : Λ →ₐ[k] A}

include m in
omit [Module k D] in
theorem exact_quotient (h : QuotientBy q e) (z : Λ) :
    q z = 0 ↔ ∃ u : D, bd u = z := by
  constructor
  · refine h.sums (fun w => ∃ u : D, bd u = w) ⟨0, map_zero bd⟩ ?_ ?_ z
    · intro x y
      have hx : x * e * e = x * e := by rw [mul_assoc, h.idem]
      have hy : e * (e * y) = e * y := by rw [← mul_assoc, h.idem]
      exact ⟨m.tensor (x*e) (e*y),
        (m.mult _ _ hx hy).trans (by rw [← mul_assoc, hx])⟩
    · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u+v, map_add bd u v⟩
  · rintro ⟨u, rfl⟩
    refine m.span (fun w => q (bd w) = 0) (by simp) ?_ ?_ u
    · intro x y hx hy
      have hx' : q x = 0 := by
        calc
          q x = q (x*e) := by rw [hx]
          _ = 0 := by rw [map_mul, h.kills, mul_zero]
      rw [m.mult x y hx hy, map_mul, hx', zero_mul]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy, zero_add]

/-- The scalar actions on D are the restrictions along k → Λ. -/
structure Scalars (k : Type*) [CommRing k] [Algebra k Λ] [Module k D]
    (act : Actions Λ D) : Prop where
  left : ∀ (r : k) u, act.L (algebraMap k Λ r) u = r • u
  right : ∀ (r : k) u, act.R (algebraMap k Λ r) u = r • u

/-- Construct the input to the linear bar calculation using only the
generator presentation, scalar restrictions and the ordinary quotient. -/
def toExtension (h : QuotientBy q e) (sc : Scalars k act) :
    PeifferLinear.Extension k A Λ D where
  bd :=
    { toFun := bd
      map_add' := map_add bd
      map_smul' := by
        intro c u
        change bd (c • u) = c • bd u
        rw [← sc.left c u, m.left_boundary, Algebra.smul_def] }
  q := q
  onto := h.onto
  exactAt z := m.exact_quotient h z
  act := act
  leftOne u := by simpa only [map_one, one_smul] using sc.left 1 u
  rightOne u := by simpa only [map_one, one_smul] using sc.right 1 u
  L_smul c x u := by
    rw [← sc.left c u, ← sc.left c (act.L x u), act.ll, act.ll, Algebra.commutes]
  R_smul c x u := by
    rw [← sc.right c u, ← sc.right c (act.R x u), act.rr, act.rr, Algebra.commutes]
  smul_L c x u := by
    rw [Algebra.smul_def, ← sc.left c (act.L x u), act.ll]
  smul_R c x u := by
    rw [Algebra.smul_def, ← sc.right c (act.R x u), act.rr, Algebra.commutes]
  left := m.left_boundary
  right := m.right_boundary
  peiffer := m.peiffer

end HigherReconstruction.BalancedModel

/-! ## One common target for both controls

Both crossed extensions act on the same kernel k through the augmentation
of the dual numbers. We compute the normalized group in these coordinates,
rather than comparing elements of two different dependent quotient types.
-/

noncomputable section
namespace HigherReconstruction.PeifferTest

open PeifferBridge FixedPhi

variable {k : Type*} [Field k]

def augmentation : Dual k →ₗ[k] k where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coefficients : FixedPhi.Actions k k (Dual k) k where
  L := LinearMap.mk₂ k (fun x u => augmentation x * u)
    (by intro x y u; simp only [map_add, add_mul])
    (by intro c x u; simp only [map_smul, smul_mul_assoc])
    (by intro x u v; simp only [mul_add])
    (by intro c x u; simp only [mul_smul_comm])
  R := LinearMap.mk₂ k (fun u x => augmentation x * u)
    (by intro u v x; simp only [mul_add])
    (by intro c u x; simp only [mul_smul_comm])
    (by intro u x y; simp only [map_add, add_mul])
    (by intro c u x; simp only [map_smul, smul_mul_assoc])
  L_one u := one_mul u
  R_one u := one_mul u
  L_mul x y u := mul_assoc x.1 y.1 u
  R_mul u x y := by
    change x.1*y.1*u = y.1*(x.1*u)
    rw [mul_comm x.1 y.1, mul_assoc]
  LR x u y := mul_left_comm x.1 y.1 u
  L_c c x u := mul_smul_comm c (augmentation x) u
  R_c c u x := mul_smul_comm c (augmentation x) u

def kernelEquiv (b : k) : LinearMap.ker (model b).bd ≃ₗ[k] k where
  toFun u := u.val.2
  invFun y := ⟨(0,y), rfl⟩
  left_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · exact ((kernel_bd u.val).mp u.property).symm
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def identification (b : k) : Coefficients (model b) (choice b) coefficients where
  e := kernelEquiv b
  left x u hu := by
    change x.1*u.2 + b*x.2*u.1 = x.1*u.2
    rw [(kernel_bd u).mp hu, mul_zero, add_zero]
  right x u _ := by
    change x.1*u.2 + 0*x.2*u.1 = x.1*u.2
    rw [zero_mul, zero_mul, add_zero]

def control (b : k) : (coefficients (k := k)).cycles := (identification b).cycle (choice b)

theorem control_formula (b : k) (x y z : Dual k) :
    (control b).val x y z = b * x.2 * y.2 * z.2 := by
  rw [control, Coefficients.cycle_formula]
  exact congrArg Prod.snd (rep_formula b x y z)

theorem dual_decompose (x : Dual k) : x = x.1 • (1 : Dual k) + x.2 • t := by
  change dual x.1 x.2 = dual (x.1*1) (x.1*0) + dual (x.2*0) (x.2*1)
  simp

theorem cycle_formula_all (g : (coefficients (k := k)).cycles) (x y z : Dual k) :
    g.val x y z = g.val t t t * x.2 * y.2 * z.2 := by
  have h : coefficients.Cycle g.val := g.property
  conv_lhs => rw [dual_decompose x, dual_decompose y, dual_decompose z]
  simp only [h.add1, h.add2, h.add3, h.smul1, h.smul2, h.smul3, h.one1, h.one2, h.one3,
    smul_eq_mul]
  ring

theorem value_of_boundary (f : Dual k → Dual k → k) (h : Normal2 k f) :
    d2 coefficients.left coefficients.right f t t t = 0 := by
  have l : f 0 t = 0 := by
    have hx := h.add1 0 0 t
    rw [add_zero] at hx
    exact (add_left_cancel (hx.symm.trans (add_zero _).symm))
  have r : f t 0 = 0 := by
    have hx := h.add2 t 0 0
    rw [add_zero] at hx
    exact (add_left_cancel (hx.symm.trans (add_zero _).symm))
  rw [d2, t_sq, l, r, sub_zero, add_zero]
  exact sub_self _

def evaluate : (coefficients (k := k)).cycles →ₗ[k] k where
  toFun g := g.val t t t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordinate : (coefficients (k := k)).HH3 →ₗ[k] k :=
  (coefficients (k := k)).boundaries.liftQ (evaluate (k := k)) (by
    rintro g ⟨f, hf, he⟩
    change g.val t t t = 0
    rw [← he, value_of_boundary f hf])

theorem coordinate_control (b : k) :
    coordinate (k := k) ((coefficients (k := k)).kappa (control b)) = b := by
  change (control b).val t t t = b
  rw [control_formula]
  change b*1*1*1 = b
  simp

/-- The entire normalized HH³ of k[t]/t² with augmentation coefficients
is identified by evaluation on (t,t,t). -/
def coordinateEquiv : (coefficients (k := k)).HH3 ≃ₗ[k] k :=
  LinearEquiv.ofBijective (coordinate (k := k)) (by
    constructor
    · intro g h
      obtain ⟨x, rfl⟩ := (coefficients (k := k)).boundaries.mkQ_surjective g
      obtain ⟨y, rfl⟩ := (coefficients (k := k)).boundaries.mkQ_surjective h
      intro e
      change x.val t t t = y.val t t t at e
      apply congrArg (coefficients (k := k)).boundaries.mkQ
      apply Subtype.ext
      funext a b c
      rw [cycle_formula_all x a b c, cycle_formula_all y a b c, e]
    · intro b
      exact ⟨(coefficients (k := k)).kappa (control b), coordinate_control b⟩)

theorem coordinateEquiv_control (b : k) :
    coordinateEquiv (k := k) ((coefficients (k := k)).kappa (control b)) = b :=
  coordinate_control b

/-- The common quotient distinguishes the parameters, including 0 and 1. -/
theorem control_eq_iff (b c : k) :
    (coefficients (k := k)).kappa (control b) = (coefficients (k := k)).kappa (control c) ↔ b = c := by
  rw [← (coordinateEquiv (k := k)).injective.eq_iff, coordinateEquiv_control, coordinateEquiv_control]

/-- Distinguish equality of classes from equality of cyclic submodules. -/
theorem control_cyclic_iff (b c : k) :
    cyclic k ((coefficients (k := k)).kappa (control b)) = cyclic k ((coefficients (k := k)).kappa (control c)) ↔
      (b = 0 ↔ c = 0) := by
  have scale (r d e : k) : r • (coefficients (k := k)).kappa (control d) = (coefficients (k := k)).kappa (control e)
      ↔ r*d = e := by
    rw [← (coordinateEquiv (k := k)).injective.eq_iff, map_smul, coordinateEquiv_control,
        coordinateEquiv_control, smul_eq_mul]
  constructor
  · intro h
    constructor
    · intro hb
      have hm := mem_cyclic (C := k) ((coefficients (k := k)).kappa (control c))
      rw [← h] at hm
      obtain ⟨r, hr⟩ := hm
      exact ((scale r b c).mp hr).symm.trans (by rw [hb, mul_zero])
    · intro hc
      have hm := mem_cyclic (C := k) ((coefficients (k := k)).kappa (control b))
      rw [h] at hm
      obtain ⟨r, hr⟩ := hm
      exact ((scale r c b).mp hr).symm.trans (by rw [hc, mul_zero])
  · intro h
    by_cases hb : b = 0
    · rw [h.mp hb, hb]
    have hc := mt h.mpr hb
    ext y
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨r * (b/c), ?_⟩
      rw [mul_smul, (scale _ _ _).mpr (div_mul_cancel₀ b hc)]
    · rintro ⟨r, rfl⟩
      refine ⟨r * (c/b), ?_⟩
      rw [mul_smul, (scale _ _ _).mpr (div_mul_cancel₀ c hb)]

end HigherReconstruction.PeifferTest
end

#print axioms HigherReconstruction.PeifferBridge.Coefficients.cycle_formula
#print axioms HigherReconstruction.PeifferBridge.Coefficients.kappa_iff_bar
#print axioms HigherReconstruction.PeifferBridge.Coefficients.kappa_independent
#print axioms HigherReconstruction.PeifferBridge.Coefficients.kappa_zero_iff
#print axioms HigherReconstruction.PeifferBridge.Coefficients.cyclic_transfer
#print axioms HigherReconstruction.PeifferBridge.fixedPhi_from_gamma
#print axioms HigherReconstruction.BalancedModel.exact_quotient
#print axioms HigherReconstruction.BalancedModel.toExtension
#print axioms HigherReconstruction.PeifferTest.coordinateEquiv_control
#print axioms HigherReconstruction.PeifferTest.control_eq_iff
#print axioms HigherReconstruction.PeifferTest.control_cyclic_iff
