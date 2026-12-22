import HigherReconstruction.BarBianchi
import Mathlib.Tactic.Ring

/-!
# Signed desuspension of the actual §4.5 word boundary

For a suspended basis input word, the scalar sign in the tensor of
the inverse suspension maps is (-1)^γ, where the weight of each input
is counted once for every later input. The same triangular exponent
changes between suspended and unsuspended coordinate arrays. The
proof compares the exact endpoint and source insertion terms, not
an abstract map postulated to implement a Hochschild differential.
-/

namespace HigherReconstruction.BarDesuspension

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi

variable {k A B : Type*} [Field k]

/-- Tensoring degree-one inverse suspensions: each crossed input
degree is counted once for each later input. -/
def phase (g : A → ℤ) : List A → ℤ
  | [] => 0
  | a :: w => (w.length : ℤ) * g a + phase g w

@[simp] theorem phase_nil (g : A → ℤ) : phase g [] = 0 := rfl
@[simp] theorem phase_cons (g : A → ℤ) (a : A) (w : List A) :
    phase g (a::w) = (w.length : ℤ) * g a + phase g w := rfl

theorem phase_append (g : A → ℤ) (l r : List A) :
    phase g (l++r) = phase g l + phase g r + (r.length : ℤ) * degree g l := by
  induction l with
  | nil => simp [degree]
  | cons a l ih =>
    simp only [List.cons_append,phase_cons,List.length_append,Nat.cast_add,ih]
    change ((l.length:ℤ)+(r.length:ℤ))*g a +
        (phase g l + phase g r + (r.length:ℤ)*degree g l) =
      ((l.length:ℤ)*g a + phase g l) + phase g r + (r.length:ℤ)*(g a+degree g l)
    ring

theorem sign_zero : koszulSign k 0 = 1 := by simp [koszulSign]
theorem sign_one : koszulSign k 1 = -1 := by unfold koszulSign; rw [if_neg (by decide)]
theorem sign_neg_one : koszulSign k (-1) = -1 := by unfold koszulSign; rw [if_neg (by decide)]

theorem sign_even (i t : ℤ) : koszulSign k (i+2*t) = koszulSign k i := by
  rw [koszulSign_add]
  have eq : koszulSign k (2*t) = 1 := by simp [koszulSign]
  rw [eq,mul_one]

theorem neg_sign (i : ℤ) : -koszulSign k i = koszulSign k (i+1) := by
  rw [koszulSign_add,sign_one,mul_neg_one]

theorem sign_smul_involutive {M : Type*} [AddCommGroup M] [Module k M]
    (n : ℤ) (x : M) : koszulSign k n • (koszulSign k n • x) = x := by
  rw [smul_smul,← koszulSign_add,show n+n = 0+2*n by ring,sign_even,sign_zero,one_smul]

/-- Same linear array represented in the other suspension convention. -/
noncomputable def twist (g : A → ℤ) (c : List A → Letters k B) (w : List A) : Letters k B :=
  koszulSign k (phase g w) • c w

theorem twist_involutive (g : A → ℤ) (c : List A → Letters k B) : twist g (twist g c) = c := by
  funext w
  exact sign_smul_involutive (phase g w) (c w)

/-- The exact sign contributed when removing the three inverse-
suspension tensors on a source insertion. The source bar operation
has suspended degree one (the inserted letter has weight deg(U)+1). -/
theorem insertion_exponent
    (g : A → ℤ) (p : ℤ) (l U r : List A) (a : A) (ga : g a = degree g U + 1) :
    phase g (l++U++r) + (p+1+degree g l) + phase g U + phase g (l++[a]++r) =
      p+1+(U.length:ℤ)*degree g l+(r.length:ℤ) +
        2*(phase g l + phase g U + phase g r + degree g l +
          (r.length:ℤ)*(degree g l + degree g U)) := by
  have e : degree g [a] = degree g U + 1 := by simpa [degree] using ga
  simp only [phase_append,phase_cons,phase_nil,List.length_nil,Nat.cast_zero,zero_mul,zero_add,
    List.length_cons,Nat.cast_one,degree_append,e,add_zero]
  ring

/-- The endpoint signs after desuspension. These identities are
checked before any cancellation of the resulting boundary. -/
theorem left_exponent (g : A → ℤ) (p : ℤ) (a : A) (r : List A) (ha : g a = -1) :
    phase g (a::r) + (p-1) + phase g r =
      p + ((a::r).length : ℤ) + 2*(phase g r - (r.length:ℤ) - 1) := by
  simp only [phase_cons,ha,List.length_cons,Nat.cast_add,Nat.cast_one]
  ring

theorem right_exponent (g : A → ℤ) (p q : ℤ) (l : List A) (a : A)
    (cochain : q = degree g l + p) :
    phase g (l++[a]) + q + phase g l = p + 2*(phase g l+degree g l) := by
  simp only [phase_append,phase_cons,phase_nil,List.length_nil,Nat.cast_zero,zero_mul,zero_add,
    List.length_cons,Nat.cast_one,one_mul,cochain]
  ring

private theorem taylor_hit (c : List A → Letters k B) (l r : List A) (a : A) :
    taylor c (word (l++[a]++r)) = c (l++[a]++r) := by
  rw [taylor_word]
  cases l <;> rfl

/-- Evaluate a cochain on a word with one inserted vector. -/
noncomputable def graft (c : List A → Letters k B) (l r : List A) :
    Letters k A →ₗ[k] Letters k B :=
  (taylor c).comp ((BarMarked.rightMul (word r)).comp ((BarMarked.leftMul (word l)).comp letter))

@[simp] theorem graft_apply (c : List A → Letters k B) (l r : List A) (v : Letters k A) :
    graft c l r v = taylor c (word l * letter v * word r) := rfl

theorem graft_basis (c : List A → Letters k B) (l r : List A) (a : A) :
    graft c l r (Finsupp.single a 1) = c (l++[a]++r) := by
  rw [graft_apply,letter_single,one_smul,← word_append,← word_append,taylor_hit]

private theorem linear_eq_support
    (F G : Letters k A →ₗ[k] Letters k B) (x : Letters k A)
    (basis : ∀ a ∈ x.support, F (Finsupp.single a 1) = G (Finsupp.single a 1)) :
    F x = G x := by
  calc
    F x = x.sum (fun a r => F (Finsupp.single a r)) := by
      rw [← map_finsuppSum,Finsupp.sum_single]
    _ = x.sum (fun a r => G (Finsupp.single a r)) := by
      apply Finsupp.sum_congr
      intro a ha
      have e : Finsupp.single a (x a) = x a • Finsupp.single a (1:k) := by
        rw [Finsupp.smul_single',mul_one]
      rw [e,map_smul,map_smul,basis a ha]
    _ = G x := by rw [← map_finsuppSum,Finsupp.sum_single]

/-- Desuspension of an ACTUAL source insertion with a homogeneous
coefficient vector, rather than just its scalar exponent. -/
theorem insertion_term_desuspend
    (g : A → ℤ) (p : ℤ) (c : List A → Letters k B) (l U r : List A)
    (x : Letters k A) (hom : ∀ a ∈ x.support, g a = degree g U + 1) :
    koszulSign k (phase g (l++U++r)) •
      (koszulSign k (p+1+degree g l) •
        graft (twist g c) l r (koszulSign k (phase g U) • x)) =
      koszulSign k (p+1+(U.length:ℤ)*degree g l+(r.length:ℤ)) • graft c l r x := by
  let F := (koszulSign k (phase g (l++U++r)) *
    koszulSign k (p+1+degree g l) * koszulSign k (phase g U)) • graft (twist g c) l r
  let G := koszulSign k (p+1+(U.length:ℤ)*degree g l+(r.length:ℤ)) • graft c l r
  have eq : F x = G x := by
    apply linear_eq_support
    intro a ha
    change (koszulSign k (phase g (l++U++r)) * koszulSign k (p+1+degree g l) *
      koszulSign k (phase g U)) • graft (twist g c) l r (Finsupp.single a 1) =
        koszulSign k (p+1+(U.length:ℤ)*degree g l+(r.length:ℤ)) •
          graft c l r (Finsupp.single a 1)
    rw [graft_basis,graft_basis,twist,smul_smul,← koszulSign_add,← koszulSign_add,← koszulSign_add,
      insertion_exponent g p l U r a (hom a ha),sign_even]
  simpa only [F,G,LinearMap.smul_apply,map_smul,smul_smul,mul_assoc,mul_left_comm,mul_comm]
    using eq


private theorem smul_sum_map {I M : Type*} [AddCommGroup M] [Module k M]
    (r : k) (l : List I) (f : I → M) :
    r • (l.map f).sum = (l.map (fun i => r • f i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [smul_add,ih]

/-- The individual source term (m_j) after desuspension. -/
noncomputable def unsuspendedSite (g : A → ℤ) (p : ℤ)
    (ops : List A → Letters k A) (c : List A → Letters k B) (x : ThreePieces A) :
    Letters k B :=
  koszulSign k (p+1+(x.2.1.length:ℤ)*degree g x.1+(x.2.2.length:ℤ)) •
    graft c x.1 x.2.2 (ops x.2.1)

theorem source_desuspend (g : A → ℤ) (p : ℤ) (ops : List A → Letters k A)
    (c : List A → Letters k B)
    (hom : ∀ U, U ≠ [] → ∀ a ∈ (ops U).support, g a = degree g U + 1) (w : List A) :
    koszulSign k (phase g w) •
      (koszulSign k (p+1) • taylor (twist g c) (insertionBar g (twist g ops) (word w))) =
    ((insertionSites w).map (unsuspendedSite g p ops c)).sum := by
  rw [insertion_term,smul_sum_map,smul_sum_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨l,U,r⟩ hi
  obtain ⟨flat,hn⟩ := mem_insertionSites.mp hi
  simp only [unsuspendedSite,twist,graft_apply]
  rw [← flat]
  have eq := insertion_term_desuspend g p c l U r (ops U) (hom U hn)
  simp only [graft_apply] at eq
  rw [← eq]
  simp only [smul_smul,koszulSign_add,mul_assoc]

private theorem degZero_nonzero (h : B → ℤ) (g : A → ℤ) (f : List A → Letters k B)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (a : A) (ne : degreeZero h (f [a]) ≠ 0) : g a = -1 := by
  obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr ne
  obtain ⟨h₁,h₂⟩ := degreeZero_support h (f [a]) hx
  have e := (grade [a] (by simp) x h₂).symm.trans h₁
  simpa [degree] using e

private theorem twist_support (g : A → ℤ) (c : List A → Letters k B)
    (w : List A) {a : B} (ha : a ∈ (twist g c w).support) : a ∈ (c w).support := by
  by_contra ne
  have z := Finsupp.notMem_support_iff.mp ne
  exact (Finsupp.mem_support_iff.mp ha) (by simp [twist,Finsupp.smul_apply,z])

theorem left_desuspend (h : B → ℤ) (g : A → ℤ) (p : ℤ)
    (f c : List A → Letters k B)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (m₂ : Letters k B →ₗ[k] Letters k B →ₗ[k] Letters k B) (a : A) (r : List A) :
    koszulSign k (phase g (a::r)) •
      (koszulSign k (p-1) • m₂ (degreeZero h (f [a])) (twist g c r)) =
      koszulSign k (p+((a::r).length:ℤ)) • m₂ (degreeZero h (f [a])) (c r) := by
  by_cases qu : degreeZero h (f [a]) = 0
  · simp only [qu,map_zero,LinearMap.zero_apply,smul_zero]
  · have ea := degZero_nonzero h g f grade a qu
    unfold twist
    rw [map_smul,smul_smul,smul_smul,← koszulSign_add,← koszulSign_add,left_exponent g p a r ea,
      sign_even]

theorem right_desuspend (h : B → ℤ) (g : A → ℤ) (p q : ℤ)
    (f c : List A → Letters k B)
    (top : ∀ w a, a ∈ (c w).support → h a = q)
    (cochain : ∀ w a, a ∈ (c w).support → h a = degree g w + p)
    (m₂ : Letters k B →ₗ[k] Letters k B →ₗ[k] Letters k B)
    (u : List A) (z : A) :
    koszulSign k (phase g (u++[z])) •
      (koszulSign k q • m₂ (twist g c u) (degreeZero h (f [z]))) =
      koszulSign k p • m₂ (c u) (degreeZero h (f [z])) := by
  by_cases et : c u = 0
  · simp only [twist,et,smul_zero,map_zero,LinearMap.zero_apply]
  · obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr et
    have eq := (top u x hx).symm.trans (cochain u x hx)
    unfold twist
    simp only [map_smul,LinearMap.smul_apply,smul_smul]
    rw [← koszulSign_add,← koszulSign_add,← add_assoc,right_exponent g p q u z eq,sign_even]

private theorem signed_endpoints
    (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ) (g : A → ℤ) (p q : ℤ)
    (b : Words k A →ₗ[k] Words k A) (f c : List A → Letters k B)
    (all : ∀ a, g a ≤ -1)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (top : ∀ i a, a ∈ (c i).support → h a = q)
    (m₂ : Letters k B →ₗ[k] Letters k B →ₗ[k] Letters k B)
    (binary : ∀ a b : B, D (word [a,b]) =
      koszulSign k (h a) • m₂ (Finsupp.single a 1) (Finsupp.single b 1))
    (a : A) (r u : List A) (z : A) (hr : r ≠ []) (hu : u ≠ [])
    (split : a :: r = u ++ [z]) :
    suspensionBoundary p D h b f c (a::r) =
      koszulSign k q • m₂ (c u) (degreeZero h (f [z])) +
        koszulSign k (p-1) • m₂ (degreeZero h (f [a])) (c r) +
          koszulSign k (p+1) • taylor c (b (word (a::r))) := by
  have eR := right_endpoint D h g f c all grade u z hu
  rw [← split] at eR
  unfold suspensionBoundary
  rw [eR,left_endpoint D h g f c all grade a r hr,
    signed_binary _ h m₂ binary,signed_binary _ h m₂ binary,
    parityLetter_grade h q _ (top u),parityLetter_grade h (-1) _
      (fun y hy => (degreeZero_support h (f [a]) hy).1)]
  simp only [map_smul,LinearMap.smul_apply,smul_smul,← koszulSign_add,sub_eq_add_neg]
  rw [← neg_smul,neg_sign]

/-- The actual finite word boundary: compare the degree-p formulation
in suspended coordinates with both explicitly desuspended binary
actions and all desuspended source insertions. -/
theorem boundary_desuspend
    (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ) (g : A → ℤ) (p q : ℤ)
    (ops : List A → Letters k A) (f c : List A → Letters k B)
    (all : ∀ a, g a ≤ -1)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w)
    (top : ∀ w a, a ∈ (c w).support → h a = q)
    (cochain : ∀ w a, a ∈ (c w).support → h a = degree g w + p)
    (hom : ∀ U, U ≠ [] → ∀ a ∈ (ops U).support, g a = degree g U + 1)
    (m₂ : Letters k B →ₗ[k] Letters k B →ₗ[k] Letters k B)
    (binary : ∀ a b : B, D (word [a,b]) =
      koszulSign k (h a) • m₂ (Finsupp.single a 1) (Finsupp.single b 1))
    (a : A) (r u : List A) (z : A) (hr : r ≠ []) (hu : u ≠ [])
    (split : a :: r = u ++ [z]) :
    koszulSign k (phase g (a::r)) •
      suspensionBoundary p D h (insertionBar g (twist g ops)) f (twist g c) (a::r) =
    koszulSign k p • m₂ (c u) (degreeZero h (f [z])) +
      koszulSign k (p+((a::r).length:ℤ)) • m₂ (degreeZero h (f [a])) (c r) +
      ((insertionSites (a::r)).map (unsuspendedSite g p ops c)).sum := by
  rw [signed_endpoints D h g p q _ f _ all grade (fun w b hb => top w b (twist_support g c w hb))
    m₂ binary a r u z hr hu split,smul_add,smul_add,left_desuspend h g p f c grade m₂,
    source_desuspend g p ops c hom]
  have e := right_desuspend h g p q f c top cochain m₂ u z
  rw [← split] at e
  rw [e]

section Classical

private def ordinaryWeight (_ : A) : ℤ := -1

private theorem deg_ordinary (w : List A) : degree ordinaryWeight w = -(w.length:ℤ) := by
  induction w with
  | nil => rfl
  | cons a r ih =>
    change -1 + degree ordinaryWeight r = -((r.length+1:ℕ):ℤ)
    rw [ih,Nat.cast_add,Nat.cast_one]
    ring

/-- In ordinary degree zero, the only source operation is the
genuine binary multiplication. -/
noncomputable def ordinaryOps (mu : Letters k A →ₗ[k] Letters k A →ₗ[k] Letters k A) :
    List A → Letters k A
  | [a,b] => mu (Finsupp.single a 1) (Finsupp.single b 1)
  | _ => 0

/-- The degree zero map has only its unary component. -/
noncomputable def ordinaryTaylor (F : Letters k A →ₗ[k] Letters k B) :
    List A → Letters k B
  | [a] => F (Finsupp.single a 1)
  | _ => 0

private theorem ordinaryOps_grade (mu : Letters k A →ₗ[k] Letters k A →ₗ[k] Letters k A)
    (U : List A) (_ : U ≠ []) (a : A) (ha : a ∈ (ordinaryOps mu U).support) :
    ordinaryWeight a = degree ordinaryWeight U + 1 := by
  rw [deg_ordinary]
  cases U with
  | nil => simp [ordinaryOps] at ha
  | cons u U =>
    cases U with
    | nil => simp [ordinaryOps] at ha
    | cons v U =>
      cases U with
      | nil => rfl
      | cons z r => simp [ordinaryOps] at ha

private theorem ordinaryTaylor_grade (F : Letters k A →ₗ[k] Letters k B)
    (U : List A) (_ : U ≠ []) (a : B) (ha : a ∈ (ordinaryTaylor F U).support) :
    ordinaryWeight a = degree ordinaryWeight U := by
  rw [deg_ordinary]
  cases U with
  | nil => simp [ordinaryTaylor] at ha
  | cons u U =>
    cases U with
    | nil => rfl
    | cons v U => simp [ordinaryTaylor] at ha

private theorem degreeZero_ordinary (x : Letters k B) :
    degreeZero ordinaryWeight x = x := by
  ext a
  simp [degreeZero,select,ordinaryWeight]

/-- The middle term in the ordinary Hochschild formula, numbered
one plus the length of the preceding word. This definition is
directly in the standard arity convention, not via a transported
suspended operator. -/
noncomputable def classicalSite (mu : Letters k A →ₗ[k] Letters k A →ₗ[k] Letters k A)
    (c : List A → Letters k B) (x : ThreePieces A) : Letters k B :=
  match x.2.1 with
  | [u,v] => koszulSign k ((x.1.length:ℤ)+1) •
      graft c x.1 x.2.2 (mu (Finsupp.single u 1) (Finsupp.single v 1))
  | _ => 0

theorem classical_middle_exponent (p l r : ℤ) :
    p+(l+2+r) + (p+1+2*(-l)+r) = l+1+2*(p+1-l+r) := by ring

theorem classical_right_sign (p n : ℤ) :
    koszulSign k (p+n) * koszulSign k p = koszulSign k n := by
  rw [← koszulSign_add,show p+n+p=n+2*p by ring,sign_even]

theorem classical_middle_sign
    (p : ℤ) (mu : Letters k A →ₗ[k] Letters k A →ₗ[k] Letters k A)
    (c : List A → Letters k B) (w : List A) :
    koszulSign k (p+(w.length:ℤ)) •
      ((insertionSites w).map (unsuspendedSite ordinaryWeight p (ordinaryOps mu) c)).sum =
    ((insertionSites w).map (classicalSite mu c)).sum := by
  rw [smul_sum_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨l,U,r⟩ hi
  obtain ⟨flat,hn⟩ := mem_insertionSites.mp hi
  cases U with
  | nil => exact (hn rfl).elim
  | cons u U =>
    cases U with
    | nil => simp [unsuspendedSite,ordinaryOps,classicalSite]
    | cons v U =>
      cases U with
      | nil =>
        change koszulSign k (p+(w.length:ℤ)) •
            (koszulSign k (p+1+2*degree ordinaryWeight l+(r.length:ℤ)) •
              graft c l r (mu (Finsupp.single u 1) (Finsupp.single v 1))) = _
        have len : (w.length:ℤ) = (l.length:ℤ)+2+(r.length:ℤ) := by
          rw [← flat]
          simp
          ring
        rw [len,smul_smul,← koszulSign_add,deg_ordinary,classical_middle_exponent,sign_even]
        rfl
      | cons z U => simp [unsuspendedSite,ordinaryOps,classicalSite]

/-- Regression on actual ordinary degree-zero words. After removal
of the common sign, the left action is positive, every source
multiplication in slot i has (-1)^i (i starts at 1), and the right
action has (-1)^n for input arity n. -/
theorem ordinary_hochschild_word
    (muA : Letters k A →ₗ[k] Letters k A →ₗ[k] Letters k A)
    (muB : Letters k B →ₗ[k] Letters k B →ₗ[k] Letters k B)
    (F : Letters k A →ₗ[k] Letters k B) (c : List A → Letters k B)
    (d : ℕ) (arity : ∀ w, w.length ≠ d → c w = 0)
    (a : A) (r u : List A) (z : A) (hr : r ≠ []) (hu : u ≠ [])
    (split : a :: r = u ++ [z]) :
    koszulSign k ((d:ℤ)-1+((a::r).length:ℤ)) •
      (koszulSign k (phase ordinaryWeight (a::r)) •
        suspensionBoundary ((d:ℤ)-1)
           (taylor (twist ordinaryWeight (ordinaryOps muB))) ordinaryWeight
           (insertionBar ordinaryWeight (twist ordinaryWeight (ordinaryOps muA)))
           (ordinaryTaylor F) (twist ordinaryWeight c) (a::r)) =
      muB (F (Finsupp.single a 1)) (c r) +
        ((insertionSites (a::r)).map (classicalSite muA c)).sum +
        koszulSign k ((a::r).length:ℤ) • muB (c u) (F (Finsupp.single z 1)) := by
  have tc : ∀ w b, b ∈ (c w).support → ordinaryWeight b = degree ordinaryWeight w + ((d:ℤ)-1) := by
    intro w b hb
    have e : w.length = d := by
      by_contra ne
      rw [arity w ne,Finsupp.support_zero] at hb
      exact (Finset.notMem_empty b) hb
    rw [deg_ordinary,e]
    simp [ordinaryWeight]
    ring
  have b₂ : ∀ x y : B, taylor (twist ordinaryWeight (ordinaryOps muB)) (word [x,y]) =
      koszulSign k (ordinaryWeight x) • muB (Finsupp.single x 1) (Finsupp.single y 1) := by
    intro x y
    rw [taylor_word]
    change koszulSign k (phase ordinaryWeight [x,y]) •
      muB (Finsupp.single x 1) (Finsupp.single y 1) = _
    simp only [phase_cons,phase_nil,List.length_cons,List.length_nil,Nat.cast_zero,Nat.cast_one,
      zero_add,one_mul,zero_mul,add_zero]
  rw [boundary_desuspend _ ordinaryWeight ordinaryWeight ((d:ℤ)-1) (-1)
    (ordinaryOps muA) (ordinaryTaylor F) c (fun _ => le_rfl) (ordinaryTaylor_grade F)
    (fun _ _ _ => rfl) tc (ordinaryOps_grade muA) muB b₂ a r u z hr hu split,
    smul_add,smul_add,classical_middle_sign _ muA c,sign_smul_involutive,smul_smul,classical_right_sign]
  simp only [degreeZero_ordinary,ordinaryTaylor]
  abel

end Classical

/-- Rescaling by the Koszul sign changes neither strict-unit
normalization nor which array entries can be nonzero. -/
theorem twist_normalized_iff (g : A → ℤ) (c : List A → Letters k B) (u : A) :
    Normalized u (twist g c) ↔ Normalized u c := by
  constructor
  · intro n w hw hl
    have e := n w hw hl
    have inv := congrFun (twist_involutive g c) w
    change koszulSign k (phase g w) • twist g c w = c w at inv
    rw [e,smul_zero] at inv
    exact inv.symm
  · intro n w hw hl
    rw [twist,n w hw hl,smul_zero]

/-- The arity term after undoing the suspension and the coefficient
shift. In stage n, p=0 yields n+1−arity, and p=1 yields
n+2−arity, matching the correction and obstruction respectively. -/
theorem layer_arity_degree (g : A → ℤ) (c : List A → Letters k B)
    (h : B → ℤ) (n p : ℤ) (w : List A) (b : B)
    (hb : b ∈ (c w).support)
    (top : ∀ a ∈ (c w).support, h a = -n-1)
    (cochain : ∀ a ∈ (c w).support, h a = degree g w + p) :
    -(degree g w+(w.length:ℤ)) = n+1+p-(w.length:ℤ) := by
  have e := (cochain b hb).symm.trans (top b hb)
  omega

theorem boundary_empty
    (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ) (g : A → ℤ) (p : ℤ)
    (ops : List A → Letters k A) (f c : List A → Letters k B) :
    suspensionBoundary p D h (insertionBar g (twist g ops)) f (twist g c) [] = 0 := by
  simp [suspensionBoundary,onLeft,onRight,insertionBar_word,insertionSites,splits]

theorem boundary_singleton
    (D : Words k B →ₗ[k] Letters k B) (h : B → ℤ) (g : A → ℤ) (p : ℤ)
    (ops : List A → Letters k A) (f c : List A → Letters k B) (a : A)
    (minimal : ops [a] = 0) :
    suspensionBoundary p D h (insertionBar g (twist g ops)) f (twist g c) [a] = 0 := by
  simp [suspensionBoundary,onLeft,onRight,insertionBar_word,insertionSites,splits,insertAt,
    twist,minimal,cuts,atoms,otherCuts,mergeFront]

section Classical

theorem middle_binary_regression
    (mu : Letters k A →ₗ[k] Letters k A →ₗ[k] Letters k A)
    (c : List A → Letters k B) (a b : A) :
    ((insertionSites [a,b]).map (classicalSite mu c)).sum =
      -graft c [] [] (mu (Finsupp.single a 1) (Finsupp.single b 1)) := by
  simp [insertionSites,splits,classicalSite,koszulSign]

theorem middle_ternary_regression
    (mu : Letters k A →ₗ[k] Letters k A →ₗ[k] Letters k A)
    (c : List A → Letters k B) (a b d : A) :
    ((insertionSites [a,b,d]).map (classicalSite mu c)).sum =
      -graft c [] [d] (mu (Finsupp.single a 1) (Finsupp.single b 1)) +
        graft c [a] [] (mu (Finsupp.single b 1) (Finsupp.single d 1)) := by
  simp [insertionSites,splits,classicalSite,koszulSign]

private theorem bare_graft_unary (F : Letters k A →ₗ[k] Letters k B) (x : Letters k A) :
    graft (ordinaryTaylor F) [] [] x = F x := by
  apply linear_eq_support
  intro a _
  rw [graft_basis]
  rfl

/-- On two inputs the comparison really is the classical
formula x·φ(y)−φ(xy)+φ(x)·y, for a non-scalar vector-valued φ. -/
theorem ordinary_binary_delta
    (muA : Letters k A →ₗ[k] Letters k A →ₗ[k] Letters k A)
    (muB : Letters k B →ₗ[k] Letters k B →ₗ[k] Letters k B)
    (F C : Letters k A →ₗ[k] Letters k B) (a b : A) :
    -suspensionBoundary 0
      (taylor (twist ordinaryWeight (ordinaryOps muB))) ordinaryWeight
      (insertionBar ordinaryWeight (twist ordinaryWeight (ordinaryOps muA)))
      (ordinaryTaylor F) (twist ordinaryWeight (ordinaryTaylor C)) [a,b] =
      muB (F (Finsupp.single a 1)) (C (Finsupp.single b 1)) -
        C (muA (Finsupp.single a 1) (Finsupp.single b 1)) +
        muB (C (Finsupp.single a 1)) (F (Finsupp.single b 1)) := by
  have ac : ∀ w, w.length ≠ 1 → ordinaryTaylor C w = 0 := by
    intro w hw
    cases w with
    | nil => rfl
    | cons x w =>
      cases w with
      | nil => exact (hw rfl).elim
      | cons y w => rfl
  have e := ordinary_hochschild_word muA muB F (ordinaryTaylor C) 1 ac a [b] [a] b
    (by simp) (by simp) rfl
  rw [middle_binary_regression,bare_graft_unary] at e
  simpa [ordinaryTaylor,phase,ordinaryWeight,koszulSign,sub_eq_add_neg] using e

end Classical
end HigherReconstruction.BarDesuspension

#print axioms HigherReconstruction.BarDesuspension.phase_append
#print axioms HigherReconstruction.BarDesuspension.twist_involutive
#print axioms HigherReconstruction.BarDesuspension.insertion_exponent
#print axioms HigherReconstruction.BarDesuspension.insertion_term_desuspend
#print axioms HigherReconstruction.BarDesuspension.source_desuspend
#print axioms HigherReconstruction.BarDesuspension.left_desuspend
#print axioms HigherReconstruction.BarDesuspension.right_desuspend
#print axioms HigherReconstruction.BarDesuspension.boundary_desuspend
#print axioms HigherReconstruction.BarDesuspension.twist_normalized_iff
#print axioms HigherReconstruction.BarDesuspension.layer_arity_degree
#print axioms HigherReconstruction.BarDesuspension.boundary_empty
#print axioms HigherReconstruction.BarDesuspension.boundary_singleton
#print axioms HigherReconstruction.BarDesuspension.ordinary_hochschild_word
#print axioms HigherReconstruction.BarDesuspension.middle_binary_regression
#print axioms HigherReconstruction.BarDesuspension.middle_ternary_regression
#print axioms HigherReconstruction.BarDesuspension.ordinary_binary_delta
