import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Degreewise finite comparison for the completed h-word construction

Section 6, `lem:completed-h-invariance`. The comparison below is by
elimination of the highest h-count in a pair of cone coordinates. It
uses no global bound on filtration length, no splitting, and no spectral
sequence convergence axiom. Graded and total quasi-isomorphisms are
defined by the actual linear maps on quotients of cycles.
-/

namespace HigherReconstruction.CompletedFiltration

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- C n is the homogeneous part of cohomological degree n in the chosen
total ambient module. Disjointness of the parts is not needed. -/
structure Grading (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] where
  C : ℤ → Submodule R M
  d : Module.End R M
  sq : ∀ x, d (d x) = 0
  shift : ∀ {n x}, x ∈ C n → d x ∈ C (n+1)

structure Chain (A : Grading R M) (B : Grading R N) where
  f : M →ₗ[R] N
  graded : ∀ {n x}, x ∈ A.C n → f x ∈ B.C n
  comm : ∀ x, f (A.d x) = B.d (f x)

variable {A : Grading R M} {B : Grading R N}

/-- Subquotient hi / lo. The total complex is the case ⊤ / ⊥. -/
structure Window (A : Grading R M) where
  hi : Submodule R M
  lo : Submodule R M
  le : lo ≤ hi
  high : ∀ {x}, x ∈ hi → A.d x ∈ hi
  low : ∀ {x}, x ∈ lo → A.d x ∈ lo

def whole (A : Grading R M) : Window A where
  hi := ⊤
  lo := ⊥
  le := bot_le
  high _ := Submodule.mem_top
  low := by intro x hx; simp at hx; simp [hx]

namespace Window

variable (W : Window A)

def Z (n : ℤ) : Submodule R M where
  carrier := {x | x ∈ A.C n ∧ x ∈ W.hi ∧ A.d x ∈ W.lo}
  zero_mem' := ⟨(A.C n).zero_mem, W.hi.zero_mem, by rw [map_zero]; exact W.lo.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx,hx',hxd⟩ ⟨hy,hy',hyd⟩
    exact ⟨(A.C n).add_mem hx hy, W.hi.add_mem hx' hy',
      by rw [map_add]; exact W.lo.add_mem hxd hyd⟩
  smul_mem' := by
    rintro c x ⟨hx,hx',hxd⟩
    exact ⟨(A.C n).smul_mem _ hx, W.hi.smul_mem _ hx',
      by rw [map_smul]; exact W.lo.smul_mem _ hxd⟩

/-- Representatives of boundaries in the subquotient. In particular a
cycle in lo is zero in the resulting cohomology. -/
def Bd (n : ℤ) : Submodule R (W.Z n) where
  carrier := {z | ∃ x, x ∈ A.C (n-1) ∧ x ∈ W.hi ∧ z.val - A.d x ∈ W.lo}
  zero_mem' := ⟨0, (A.C _).zero_mem, W.hi.zero_mem, by
    change (0:M) - A.d 0 ∈ W.lo
    rw [map_zero, sub_zero]
    exact W.lo.zero_mem⟩
  add_mem' := by
    rintro z w ⟨x,hx,hx',hxd⟩ ⟨y,hy,hy',hyd⟩
    refine ⟨x + y, (A.C _).add_mem hx hy, W.hi.add_mem hx' hy', ?_⟩
    change z.val + w.val - A.d (x + y) ∈ W.lo
    rw [map_add, add_sub_add_comm]
    exact W.lo.add_mem hxd hyd
  smul_mem' := by
    rintro c z ⟨x,hx,hx',hxd⟩
    refine ⟨c • x, (A.C _).smul_mem _ hx, W.hi.smul_mem _ hx', ?_⟩
    change c • z.val - A.d (c • x) ∈ W.lo
    rw [map_smul, ← smul_sub]
    exact W.lo.smul_mem _ hxd

abbrev H (n : ℤ) := W.Z n ⧸ W.Bd n

theorem zero_iff (n : ℤ) (z : W.Z n) :
    (Submodule.Quotient.mk z : W.H n) = 0 ↔
      ∃ x, x ∈ A.C (n-1) ∧ x ∈ W.hi ∧ z.val - A.d x ∈ W.lo :=
  Submodule.Quotient.mk_eq_zero _

end Window

structure Compatible (F : Chain A B) (W : Window A) (W' : Window B) : Prop where
  high : ∀ {x}, x ∈ W.hi → F.f x ∈ W'.hi
  low : ∀ {x}, x ∈ W.lo → F.f x ∈ W'.lo

def wholeMap (F : Chain A B) : Compatible F (whole A) (whole B) where
  high _ := Submodule.mem_top
  low := by intro x hx; simp [whole] at hx; simp [whole, hx]

namespace Compatible

variable {F : Chain A B} {W : Window A} {W' : Window B} (f : Compatible F W W')

def cycles (n : ℤ) : W.Z n →ₗ[R] W'.Z n where
  toFun x := ⟨F.f x.val, F.graded x.property.1, f.high x.property.2.1,
    by rw [← F.comm]; exact f.low x.property.2.2⟩
  map_add' x y := Subtype.ext (map_add F.f x.val y.val)
  map_smul' c x := Subtype.ext (map_smul F.f c x.val)

def onH (n : ℤ) : W.H n →ₗ[R] W'.H n :=
  (W.Bd n).mapQ (W'.Bd n) (f.cycles n) (by
    rintro z ⟨x,hx,hx',h⟩
    refine ⟨F.f x, F.graded hx, f.high hx', ?_⟩
    change F.f z.val - B.d (F.f x) ∈ W'.lo
    rw [← F.comm, ← map_sub]
    exact f.low h)

theorem onH_mk (n : ℤ) (z : W.Z n) :
    f.onH n (Submodule.Quotient.mk z) = Submodule.Quotient.mk (f.cycles n z) :=
  Submodule.mapQ_apply _ _ _ _

/-- One filtration step: first use injectivity in degree n+1 to find
a primitive u for a modulo the lower stage. Then lift the residual cycle
b − f u using surjectivity in degree n. -/
theorem lower (n : ℤ)
    (hi : Function.Injective (f.onH (n+1))) (hs : Function.Surjective (f.onH n))
    {a : M} {b : N} (ha : a ∈ A.C (n+1)) (hb : b ∈ B.C n)
    (ha' : a ∈ W.hi) (hb' : b ∈ W'.hi)
    (hda : A.d a ∈ W.lo) (hdb : B.d b - F.f a ∈ W'.lo) :
    ∃ u v, u ∈ A.C n ∧ v ∈ B.C (n-1) ∧ u ∈ W.hi ∧ v ∈ W'.hi ∧
      a - A.d u ∈ W.lo ∧ b - F.f u - B.d v ∈ W'.lo := by
  let z : W.Z (n+1) := ⟨a,ha,ha',hda⟩
  have hz : f.onH (n+1) (Submodule.Quotient.mk z) = 0 := by
    rw [f.onH_mk, W'.zero_iff]
    refine ⟨b, by simpa using hb, hb', ?_⟩
    change F.f a - B.d b ∈ W'.lo
    rw [← neg_sub]
    exact W'.lo.neg_mem hdb
  have hzero := hi (hz.trans (map_zero _).symm)
  obtain ⟨u,hu,hu',hdu⟩ := (W.zero_iff _ z).mp hzero
  rw [add_sub_cancel_right] at hu
  change a - A.d u ∈ W.lo at hdu
  have hb₀ : b - F.f u ∈ W'.Z n := by
    refine ⟨(B.C n).sub_mem hb (F.graded hu), W'.hi.sub_mem hb' (f.high hu'), ?_⟩
    have he := W'.lo.add_mem hdb (f.low hdu)
    rw [map_sub, F.comm, sub_add_sub_cancel] at he
    rwa [map_sub]
  let y : W'.Z n := ⟨_,hb₀⟩
  obtain ⟨c,hc⟩ := hs (Submodule.Quotient.mk y)
  induction c using Submodule.Quotient.induction_on with
  | _ w =>
    rw [f.onH_mk] at hc
    have hrev := hc.symm
    rw [Submodule.Quotient.eq] at hrev
    obtain ⟨v,hv,hv',hdv⟩ := hrev
    refine ⟨u+w.val,v,(A.C n).add_mem hu w.property.1,hv,
      W.hi.add_mem hu' w.property.2.1,hv',?_,?_⟩
    · rw [map_add, ← sub_sub]
      exact W.lo.sub_mem hdu w.property.2.2
    · change b - F.f u - F.f w.val - B.d v ∈ W'.lo at hdv
      rw [map_add, ← sub_sub]
      exact hdv

end Compatible

/-- Elementwise exactness of the mapping cone (using b,d b = f a as
the cycle convention); neither term is required to be bounded. -/
def ConeExact (F : Chain A B) : Prop :=
  ∀ (n : ℤ) (a : M) (b : N), a ∈ A.C (n+1) → b ∈ B.C n →
    A.d a = 0 → B.d b = F.f a →
      ∃ u v, u ∈ A.C n ∧ v ∈ B.C (n-1) ∧ a = A.d u ∧ b = F.f u + B.d v

def QuasiIso (F : Chain A B) : Prop := ∀ n, Function.Bijective ((wholeMap F).onH n)

variable {F : Chain A B}

theorem QuasiIso.cone (h : QuasiIso F) : ConeExact F := by
  intro n a b ha hb hda hdb
  obtain ⟨u,v,hu,hv,_,_,h₁,h₂⟩ :=
    (wholeMap F).lower n (h _).1 (h _).2 ha hb Submodule.mem_top Submodule.mem_top
      (by simp [whole,hda]) (by simp [whole,hdb])
  simp only [whole, Submodule.mem_bot, sub_eq_zero] at h₁ h₂
  exact ⟨u,v,hu,hv,h₁,eq_add_of_sub_eq' h₂⟩

theorem ConeExact.quasiIso (h : ConeExact F) : QuasiIso F := by
  intro n
  constructor
  · have kernel : ∀ t, (wholeMap F).onH n t = 0 → t = 0 := by
      intro t
      induction t using Submodule.Quotient.induction_on with
      | _ z =>
        intro he
        rw [Compatible.onH_mk, Window.zero_iff] at he
        obtain ⟨b,hb,_,hdb⟩ := he
        change F.f z.val - B.d b ∈ (⊥ : Submodule R N) at hdb
        have hda := z.property.2.2
        simp only [whole, Submodule.mem_bot, sub_eq_zero] at hdb hda
        obtain ⟨u,_,hu,_,heu,_⟩ := h (n-1) z.val b (by simpa using z.property.1) hb hda hdb.symm
        rw [Window.zero_iff]
        exact ⟨u,hu,Submodule.mem_top,by simp [whole,heu]⟩
    intro x y hxy
    exact sub_eq_zero.mp (kernel (x-y) (by rw [map_sub,hxy,sub_self]))
  · intro t
    induction t using Submodule.Quotient.induction_on with
    | _ z =>
      have hz := z.property.2.2
      simp only [whole, Submodule.mem_bot] at hz
      obtain ⟨u,v,hu,hv,hdu,hv'⟩ :=
        h n 0 z.val (A.C _).zero_mem z.property.1 (map_zero _) (by rw [hz,map_zero])
      let w : (whole A).Z n := ⟨u,hu,Submodule.mem_top,by simp [whole,← hdu]⟩
      refine ⟨Submodule.Quotient.mk w, ?_⟩
      rw [Compatible.onH_mk]
      symm
      rw [Submodule.Quotient.eq]
      refine ⟨v,hv,Submodule.mem_top,?_⟩
      change z.val - F.f u - B.d v ∈ (⊥ : Submodule R N)
      simp [hv']

/-- Increasing filtration by h-count: stage 0 is empty; stage q+1 means
at most q copies. A word in degree n has at most max(−n,0) copies. -/
structure HFiltration (A : Grading R M) where
  F : ℕ → Submodule R M
  initial : F 0 = ⊥
  mono : Monotone F
  stable : ∀ i, ∀ {x}, x ∈ F i → A.d x ∈ F i
  exhaust : ∀ n : ℤ, A.C n ≤ F ((-n).toNat + 1)

namespace HFiltration

def layer (S : HFiltration A) (i : ℕ) : Window A where
  hi := S.F (i+1)
  lo := S.F i
  le := S.mono (Nat.le_succ _)
  high := S.stable _
  low := S.stable _

end HFiltration

structure Filtered (F : Chain A B) (S : HFiltration A) (T : HFiltration B) : Prop where
  stable : ∀ i, ∀ {x}, x ∈ S.F i → F.f x ∈ T.F i

namespace Filtered

variable {S : HFiltration A} {T : HFiltration B} (f : Filtered F S T)

def layer (i : ℕ) : Compatible F (S.layer i) (T.layer i) where
  high := f.stable _
  low := f.stable _

def GradedIso : Prop := ∀ i n, Function.Bijective ((f.layer i).onH n)

/-- Fill the cone by successively removing its leading h-count. -/
theorem fill (h : f.GradedIso) (n : ℤ) (i : ℕ) (a : M) (b : N)
    (ha : a ∈ A.C (n+1)) (hb : b ∈ B.C n)
    (hda : A.d a = 0) (hdb : B.d b = F.f a)
    (xa : a ∈ S.F i) (xb : b ∈ T.F i) :
    ∃ u v, u ∈ A.C n ∧ v ∈ B.C (n-1) ∧ a = A.d u ∧ b = F.f u + B.d v := by
  induction i generalizing a b with
  | zero =>
    rw [S.initial, Submodule.mem_bot] at xa
    rw [T.initial, Submodule.mem_bot] at xb
    exact ⟨0,0,(A.C _).zero_mem,(B.C _).zero_mem,by simp [xa],by simp [xb]⟩
  | succ i ih =>
    obtain ⟨u,v,hu,hv,_,_,h₁,h₂⟩ :=
      (f.layer i).lower n (h i _).1 (h i _).2 ha hb xa xb
        (by rw [hda]; exact (S.F i).zero_mem)
        (by rw [hdb,sub_self]; exact (T.F i).zero_mem)
    have hA : a - A.d u ∈ A.C (n+1) := (A.C _).sub_mem ha (A.shift hu)
    have hB : b - F.f u - B.d v ∈ B.C n := (B.C _).sub_mem
      ((B.C _).sub_mem hb (F.graded hu)) (by simpa using B.shift hv)
    have hA' : A.d (a - A.d u) = 0 := by rw [map_sub,hda,A.sq,sub_zero]
    have hB' : B.d (b - F.f u - B.d v) = F.f (a - A.d u) := by
      rw [map_sub,map_sub,B.sq,sub_zero,hdb,map_sub,F.comm]
    obtain ⟨u',v',hu',hv',he,hg⟩ := ih _ _ hA hB hA' hB' h₁ h₂
    refine ⟨u+u',v+v',(A.C _).add_mem hu hu',(B.C _).add_mem hv hv',?_,?_⟩
    · rw [map_add]
      exact eq_add_of_sub_eq' he
    · rw [map_add,map_add]
      calc
        b = (b - F.f u - B.d v) + F.f u + B.d v := by abel
        _ = _ := by rw [hg]; abel

/-- The associated graded check suffices; even unbounded h-word complexes
need no extra convergence assumption under this degreewise exhaustion. -/
theorem compare (h : f.GradedIso) : QuasiIso F := by
  apply ConeExact.quasiIso
  intro n a b ha hb hda hdb
  let j := (-(n+1)).toNat + 1
  let k := (-n).toNat + 1
  exact f.fill h n (max j k) a b ha hb hda hdb
    (S.mono (le_max_left j k) (S.exhaust (n+1) ha))
    (T.mono (le_max_right j k) (T.exhaust n hb))

end Filtered

/-- Right multiplication by e, left multiplication by e, or their
composite gives such a chain projector. -/
structure Projector (A : Grading R M) where
  p : Module.End R M
  idem : ∀ x, p (p x) = p x
  preserves : ∀ {n x}, x ∈ A.C n → p x ∈ A.C n
  comm : ∀ x, p (A.d x) = A.d (p x)

namespace Projector

variable (P : Projector A) (Q : Projector B)

def fixed : Submodule R M where
  carrier := {x | P.p x = x}
  zero_mem' := map_zero _
  add_mem' := by
    intro x y hx hy
    exact (map_add P.p x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro c x hx
    exact (map_smul P.p c x).trans (congrArg (c • ·) hx)

def corner : Grading R M where
  C n := A.C n ⊓ P.fixed
  d := A.d
  sq := A.sq
  shift := by
    intro n x hx
    exact ⟨A.shift hx.1, (P.comm x).trans (congrArg A.d hx.2)⟩

def cornerMap (F : Chain A B) (hf : ∀ x, F.f (P.p x) = Q.p (F.f x)) :
    Chain P.corner Q.corner where
  f := F.f
  graded := by
    intro n x hx
    exact ⟨F.graded hx.1, (hf x).symm.trans (congrArg F.f hx.2)⟩
  comm := F.comm

/-- The corner assertion of lines 2623–25, derived from the original map
being a quasi-isomorphism and commuting with the projections. -/
theorem corner_quasi (hf : ∀ x, F.f (P.p x) = Q.p (F.f x))
    (h : QuasiIso F) : QuasiIso (P.cornerMap Q F hf) := by
  apply ConeExact.quasiIso
  intro n a b ha hb hda hdb
  obtain ⟨u,v,hu,hv,h₁,h₂⟩ := h.cone n a b ha.1 hb.1 hda hdb
  refine ⟨P.p u,Q.p v,⟨P.preserves hu,P.idem _⟩,⟨Q.preserves hv,Q.idem _⟩,?_,?_⟩
  · change a = A.d (P.p u)
    rw [← P.comm,← h₁]
    exact (show P.p a = a from ha.2).symm
  · change b = F.f (P.p u) + B.d (Q.p v)
    rw [hf,← Q.comm,← map_add,← h₂]
    exact (show Q.p b = b from hb.2).symm

end Projector

/-- Good truncation used in `thm:ordinary-completed-bridge`. -/
def truncate (A : Grading R M) : Grading R M where
  C n := if n < 0 then A.C n else if n = 0 then A.C 0 ⊓ LinearMap.ker A.d else ⊥
  d := A.d
  sq := A.sq
  shift := by
    intro n x hx
    split_ifs at hx ⊢ <;> try omega
    · exact A.shift hx
    · exact ⟨by simpa [show n = -1 by omega] using A.shift hx, A.sq x⟩
    · exact (Submodule.mem_bot _).mpr hx.2
    · rw [Submodule.mem_bot] at hx ⊢
      rw [hx,map_zero]

theorem truncate_le (A : Grading R M) (n : ℤ) : (truncate A).C n ≤ A.C n := by
  simp only [truncate]
  split_ifs with h h'
  · exact le_rfl
  · subst n; exact inf_le_left
  · exact bot_le

theorem truncate_neg (A : Grading R M) {n : ℤ} (h : n < 0) :
    (truncate A).C n = A.C n := by simp [truncate,h]

theorem truncate_pos (A : Grading R M) {n : ℤ} (h : 0 < n) :
    (truncate A).C n = ⊥ := by simp [truncate, not_lt.mpr h.le, ne_of_gt h]

theorem truncate_zero (A : Grading R M) :
    (truncate A).C 0 = A.C 0 ⊓ LinearMap.ker A.d := by simp [truncate]

def truncInclusion (A : Grading R M) : Chain (truncate A) A where
  f := LinearMap.id
  graded := fun {n _} h => truncate_le A n h
  comm _ := rfl

def truncMap (F : Chain A B) : Chain (truncate A) (truncate B) where
  f := F.f
  graded := by
    intro n x hx
    rcases lt_trichotomy n 0 with h|h|h
    · rw [truncate_neg _ h] at hx ⊢
      exact F.graded hx
    · subst n
      rw [truncate_zero] at hx ⊢
      refine ⟨F.graded hx.1,?_⟩
      change B.d (F.f x) = 0
      rw [← F.comm, show A.d x = 0 from hx.2, map_zero]
    · rw [truncate_pos _ h,Submodule.mem_bot] at hx ⊢
      rw [hx,map_zero]
  comm := F.comm

def NoPositive (A : Grading R M) : Prop :=
  ∀ n : ℤ, 0 < n → ∀ x ∈ A.C n, A.d x = 0 →
    ∃ y ∈ A.C (n-1), A.d y = x

/-- Vanishing propagates in *both* directions along a zigzag. -/
theorem QuasiIso.positive_iff (h : QuasiIso F) : NoPositive A ↔ NoPositive B := by
  constructor
  · intro hp n hn b hb hdb
    obtain ⟨u,v,hu,hv,h₁,h₂⟩ := h.cone n 0 b (A.C _).zero_mem hb (map_zero _)
      (by rw [hdb,map_zero])
    obtain ⟨y,hy,hey⟩ := hp n hn u hu h₁.symm
    refine ⟨F.f y + v,(B.C _).add_mem (F.graded hy) hv,?_⟩
    rw [map_add,← F.comm,hey,h₂]
  · intro hp n hn a ha hda
    obtain ⟨b,hb,hdb⟩ := hp n hn (F.f a) (F.graded ha) (by rw [← F.comm,hda,map_zero])
    obtain ⟨u,_,hu,_,he,_⟩ := h.cone (n-1) a b (by simpa using ha) hb hda hdb
    exact ⟨u,hu,he.symm⟩

theorem NoPositive.inclusion (h : NoPositive A) : QuasiIso (truncInclusion A) := by
  apply ConeExact.quasiIso
  intro n a b ha hb _ hdb
  change A.d b = a at hdb
  rcases lt_trichotomy n 0 with hn|hn|hn
  · exact ⟨b,0,by rwa [truncate_neg _ hn],(A.C _).zero_mem,hdb.symm,
      by change b = b + A.d 0; rw [map_zero,add_zero]⟩
  · subst n
    rw [truncate_pos _ (by omega),Submodule.mem_bot] at ha
    exact ⟨b,0,by rw [truncate_zero]; exact ⟨hb,hdb.trans ha⟩,(A.C _).zero_mem,
      hdb.symm,by change b = b + A.d 0; rw [map_zero,add_zero]⟩
  · rw [truncate_pos _ (by omega),Submodule.mem_bot] at ha
    obtain ⟨v,hv,he⟩ := h n hn b hb (hdb.trans ha)
    exact ⟨0,v,((truncate A).C _).zero_mem,hv,by rw [map_zero,ha],
      by rw [map_zero,zero_add,he]⟩

theorem QuasiIso.truncate (h : QuasiIso F) : QuasiIso (truncMap F) := by
  apply ConeExact.quasiIso
  intro n a b ha hb hda hdb
  by_cases hn : 0 < n
  · rw [truncate_pos _ (by omega),Submodule.mem_bot] at ha
    rw [truncate_pos _ hn,Submodule.mem_bot] at hb
    exact ⟨0,0,Submodule.zero_mem _,Submodule.zero_mem _,by rw [map_zero,ha],
      by rw [map_zero,map_zero,add_zero,hb]⟩
  obtain ⟨u,v,hu,hv,h₁,h₂⟩ :=
    h.cone n a b (truncate_le A _ ha) (truncate_le B _ hb) hda hdb
  refine ⟨u,v,?_,by rwa [truncate_neg _ (by omega)],h₁,h₂⟩
  by_cases h0 : n = 0
  · subst n
    rw [truncate_zero]
    rw [truncate_pos _ (by omega),Submodule.mem_bot] at ha
    exact ⟨hu,h₁.symm.trans ha⟩
  · rwa [truncate_neg _ (by omega)]

#print axioms Compatible.lower
#print axioms Filtered.compare
#print axioms Projector.corner_quasi
#print axioms QuasiIso.positive_iff
#print axioms NoPositive.inclusion
#print axioms QuasiIso.truncate

end HigherReconstruction.CompletedFiltration
