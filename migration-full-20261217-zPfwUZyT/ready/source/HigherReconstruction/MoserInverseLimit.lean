import HigherReconstruction.MoserProducts

/-! Realization of the compatible finite automorphisms in Corollary 7.1.
The coordinates are the actual homogeneous word polynomials; finite
multiplication is their convolution, not an unspecified algebra operation. -/
noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

variable {k X : Type*} [Field k] {w : X → ℕ}

abbrev Jet (k X : Type*) [Field k] (n : ℕ) := Fin n → Poly k X

def cut (n : ℕ) (P : Series k X) : Jet k X n := fun i => P i.val

def lower {m n : ℕ} (h : n ≤ m) (P : Jet k X m) : Jet k X n :=
  fun i => P ⟨i.val, i.isLt.trans_le h⟩

@[simp] theorem lower_cut {m n : ℕ} (h : n ≤ m) (P : Series k X) :
    lower h (cut m P) = cut n P := rfl

def pad {n : ℕ} (P : Jet k X n) : Series k X :=
  fun d => if h : d < n then P ⟨d,h⟩ else 0

@[simp] theorem cut_pad {n : ℕ} (P : Jet k X n) : cut n (pad P) = P := by
  funext i
  exact dif_pos i.isLt

def Good {n : ℕ} (w : X → ℕ) (P : Jet k X n) : Prop :=
  ∀ i : Fin n, P i ∈ homogeneous k w i.val

def multiply {n : ℕ} (P Q : Jet k X n) : Jet k X n :=
  cut n (times (pad P) (pad Q))

@[simp] theorem multiply_cut (n : ℕ) (P Q : Series k X) :
    multiply (cut n P) (cut n Q) = cut n (times P Q) := by
  funext i
  dsimp only [multiply, cut, times]
  apply Finset.sum_congr rfl
  intro ab hab
  have he := Finset.mem_antidiagonal.mp hab
  have ha : ab.1 < n := by omega
  have hb : ab.2 < n := by omega
  simp only [pad, dif_pos ha, dif_pos hb, cut]

theorem sep {P Q : Series k X} (h : ∀ n, cut n P = cut n Q) : P = Q := by
  funext d
  exact congrFun (h (d+1)) ⟨d, Nat.lt_succ_self d⟩

def scalarUnit (k X : Type*) [Field k] : Series k X := put 0 (word k ([] : List X))

/-- At unit weights these are exactly the word-length coordinates in the source. -/
theorem unitWeight (u : List X) : wt (fun _ : X => 1) u = u.length := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    simp only [wt, List.length_cons, ih]
    omega

abbrev Finished (k X : Type*) [Field k] (w : X → ℕ) :=
  {P : Series k X // Graded w P}

abbrev Truncated (k X : Type*) [Field k] (w : X → ℕ) (n : ℕ) :=
  {P : Jet k X n // Good w P}

def trunc (n : ℕ) (P : Finished k X w) : Truncated k X w n :=
  ⟨cut n P.val, fun i => P.property i.val⟩

def rest {m n : ℕ} (h : n ≤ m) (P : Truncated k X w m) : Truncated k X w n :=
  ⟨lower h P.val, fun i => P.property ⟨i.val, i.isLt.trans_le h⟩⟩

@[simp] theorem rest_trunc {m n : ℕ} (h : n ≤ m) (P : Finished k X w) :
    rest h (trunc m P) = trunc n P := rfl

theorem rest_comp {m j n : ℕ} (h : n ≤ j) (e : j ≤ m) (P : Truncated k X w m) :
    rest h (rest e P) = rest (h.trans e) P := rfl

/-- A family chosen using only the successor transporter maps is enough. -/
theorem compatible_of_step
    (g : ∀ n, Truncated k X w n → Truncated k X w n)
    (hs : ∀ n P, rest (Nat.le_succ n) (g (n+1) P) = g n (rest (Nat.le_succ n) P))
    (m n : ℕ) (h : n ≤ m) (P : Truncated k X w m) :
    rest h (g m P) = g n (rest h P) := by
  induction h with
  | refl => rfl
  | @step j h ih =>
    rw [← rest_comp h (Nat.le_succ j), hs j, ih, rest_comp]

theorem pad_good {n : ℕ} (P : Truncated k X w n) :
    Graded w (pad P.val) := by
  intro d
  by_cases h : d < n
  · rw [pad, dif_pos h]
    exact P.property ⟨d,h⟩
  · rw [pad, dif_neg h]
    exact (homogeneous k w d).zero_mem

/-- Algebraic commutator subspace of the finite coefficient algebra. -/
def jetComms (k X : Type*) [Field k] (n : ℕ) : Submodule k (Jet k X n) :=
  Submodule.span k {P | ∃ Q R, P = multiply Q R - multiply R Q}

theorem jet_trace_mul {n : ℕ} (P Q : Jet k X n) (i : Fin n) :
    trace k X (multiply P Q i) = trace k X (multiply Q P i) :=
  trace_times (pad P) (pad Q) i.val

theorem jetComms_trace_zero {n : ℕ} {S : Jet k X n}
    (hS : S ∈ jetComms k X n) (i : Fin n) : trace k X (S i) = 0 := by
  induction hS using Submodule.span_induction with
  | mem P h =>
    obtain ⟨Q, R, rfl⟩ := h
    change trace k X (multiply Q R i - multiply R Q i) = 0
    rw [map_sub, jet_trace_mul, sub_self]
  | zero => exact map_zero _
  | add P Q _ _ hp hq =>
    change trace k X (P i + Q i) = 0
    rw [map_add, hp, hq, add_zero]
  | smul a P _ hp =>
    change trace k X (a • P i) = 0
    rw [map_smul, hp, smul_zero]

def fMul (P Q : Finished k X w) : Finished k X w :=
  ⟨times P.val Q.val, P.property.times Q.property⟩

def fAdd (P Q : Finished k X w) : Finished k X w :=
  ⟨P.val+Q.val, fun d => (homogeneous k w d).add_mem (P.property d) (Q.property d)⟩

def fScale (a : k) (P : Finished k X w) : Finished k X w :=
  ⟨a • P.val, fun d => (homogeneous k w d).smul_mem a (P.property d)⟩

def fUnit : Finished k X w :=
  ⟨scalarUnit k X, put_graded (word_mem w [] rfl)⟩

def jMul {n : ℕ} (P Q : Truncated k X w n) : Truncated k X w n :=
  trunc n (fMul ⟨pad P.val, pad_good P⟩ ⟨pad Q.val, pad_good Q⟩)

def jAdd {n : ℕ} (P Q : Truncated k X w n) : Truncated k X w n :=
  ⟨P.val+Q.val, fun i => (homogeneous k w i.val).add_mem (P.property i) (Q.property i)⟩

def jScale {n : ℕ} (a : k) (P : Truncated k X w n) : Truncated k X w n :=
  ⟨a • P.val, fun i => (homogeneous k w i.val).smul_mem a (P.property i)⟩

theorem trunc_mul (n : ℕ) (P Q : Finished k X w) :
    trunc n (fMul P Q) = jMul (trunc n P) (trunc n Q) :=
  Subtype.ext (multiply_cut n P.val Q.val).symm

theorem trunc_add (n : ℕ) (P Q : Finished k X w) :
    trunc n (fAdd P Q) = jAdd (trunc n P) (trunc n Q) := rfl

theorem trunc_scale (n : ℕ) (a : k) (P : Finished k X w) :
    trunc n (fScale a P) = jScale a (trunc n P) := rfl

theorem trunc_sep {P Q : Finished k X w} (h : ∀ n, trunc n P = trunc n Q) : P = Q :=
  Subtype.ext <| sep fun n => congrArg Subtype.val (h n)

structure JetTower (k X : Type*) [Field k] (w : X → ℕ) where
  maps : ∀ n, Truncated k X w n ≃ Truncated k X w n
  commutes : ∀ m n (h : n ≤ m) P, rest h (maps m P) = maps n (rest h P)
  mul : ∀ n P Q, maps n (jMul P Q) = jMul (maps n P) (maps n Q)
  add : ∀ n P Q, maps n (jAdd P Q) = jAdd (maps n P) (maps n Q)
  scale : ∀ n a P, maps n (jScale a P) = jScale a (maps n P)
  unit : ∀ n, maps n (trunc n fUnit) = trunc n fUnit
  aug : ∀ P, maps 1 P = P

theorem JetTower.inverse_commutes (A : JetTower k X w) (m n : ℕ) (h : n ≤ m)
    (P : Truncated k X w m) :
    rest h ((A.maps m).symm P) = (A.maps n).symm (rest h P) := by
  apply (A.maps n).injective
  rw [← A.commutes m n h]
  simp

def assemble (g : ∀ n, Truncated k X w n → Truncated k X w n)
    (P : Finished k X w) : Finished k X w :=
  ⟨fun d => (g (d+1) (trunc (d+1) P)).val ⟨d, Nat.lt_succ_self d⟩,
   fun d => (g (d+1) (trunc (d+1) P)).property ⟨d, Nat.lt_succ_self d⟩⟩

theorem trunc_assemble {g : ∀ n, Truncated k X w n → Truncated k X w n}
    (c : ∀ m n (h : n ≤ m) P, rest h (g m P) = g n (rest h P))
    (n : ℕ) (P : Finished k X w) : trunc n (assemble g P) = g n (trunc n P) := by
  apply Subtype.ext
  funext i
  exact (congrArg (fun J : Truncated k X w (i.val+1) =>
    J.val ⟨i.val,Nat.lt_succ_self i.val⟩) (c n (i.val+1) i.isLt (trunc n P))).symm

def JetTower.toEquiv (A : JetTower k X w) : Finished k X w ≃ Finished k X w where
  toFun := assemble (fun n => A.maps n)
  invFun := assemble (fun n => (A.maps n).symm)
  left_inv P := by
    apply trunc_sep
    intro n
    rw [trunc_assemble A.inverse_commutes, trunc_assemble A.commutes]
    exact (A.maps n).symm_apply_apply _
  right_inv P := by
    apply trunc_sep
    intro n
    rw [trunc_assemble A.commutes, trunc_assemble A.inverse_commutes]
    exact (A.maps n).apply_symm_apply _

theorem JetTower.trunc_equiv (A : JetTower k X w) (n : ℕ) (P : Finished k X w) :
    trunc n (A.toEquiv P) = A.maps n (trunc n P) :=
  trunc_assemble A.commutes n P

theorem JetTower.trunc_symm (A : JetTower k X w) (n : ℕ) (P : Finished k X w) :
    trunc n (A.toEquiv.symm P) = (A.maps n).symm (trunc n P) :=
  trunc_assemble A.inverse_commutes n P

theorem JetTower.product (A : JetTower k X w) (P Q : Finished k X w) :
    A.toEquiv (fMul P Q) = fMul (A.toEquiv P) (A.toEquiv Q) := by
  apply trunc_sep
  intro n
  rw [A.trunc_equiv, trunc_mul, trunc_mul, A.trunc_equiv, A.trunc_equiv, A.mul]

theorem JetTower.sum (A : JetTower k X w) (P Q : Finished k X w) :
    A.toEquiv (fAdd P Q) = fAdd (A.toEquiv P) (A.toEquiv Q) := by
  apply trunc_sep
  intro n
  rw [A.trunc_equiv, trunc_add, trunc_add, A.trunc_equiv, A.trunc_equiv, A.add]

theorem JetTower.smul (A : JetTower k X w) (a : k) (P : Finished k X w) :
    A.toEquiv (fScale a P) = fScale a (A.toEquiv P) := by
  apply trunc_sep
  intro n
  rw [A.trunc_equiv, trunc_scale, trunc_scale, A.trunc_equiv, A.scale]

theorem JetTower.one (A : JetTower k X w) : A.toEquiv fUnit = fUnit := by
  apply trunc_sep
  intro n
  rw [A.trunc_equiv, A.unit]

theorem JetTower.augmentation (A : JetTower k X w) (P : Finished k X w) :
    (A.toEquiv P).val 0 = P.val 0 := by
  have h : trunc 1 (A.toEquiv P) = trunc 1 P := (A.trunc_equiv 1 P).trans (A.aug _)
  exact congrArg (fun J : Truncated k X w 1 => J.val 0) h

theorem JetTower.bicontinuous (A : JetTower k X w) (n : ℕ) (P Q : Finished k X w) :
    trunc n (A.toEquiv P) = trunc n (A.toEquiv Q) ↔ trunc n P = trunc n Q := by
  rw [A.trunc_equiv, A.trunc_equiv]
  exact (A.maps n).injective.eq_iff

theorem JetTower.transports [Fintype X] (hw : ∀ i, 0 < w i)
    (A : JetTower k X w) (W V : Finished k X w)
    (hWV : ∀ (n : ℕ) (d : Fin n),
      trace k X ((A.maps n (trunc n W)).val d) = trace k X ((trunc n V).val d)) :
    ArrowApprox w (allComms k w) ((A.toEquiv W).val - V.val) := by
  apply (cyclic_iff_all hw (A.toEquiv W).property V.property).mp
  intro d
  have h := hWV (d+1) ⟨d, Nat.lt_succ_self d⟩
  rw [← A.trunc_equiv] at h
  exact h

theorem JetTower.transports_mod_jetComms [Fintype X] (hw : ∀ i, 0 < w i)
    (A : JetTower k X w) (W V : Finished k X w)
    (hWV : ∀ n, (A.maps n (trunc n W)).val - (trunc n V).val ∈ jetComms k X n) :
    ArrowApprox w (allComms k w) ((A.toEquiv W).val - V.val) := by
  apply A.transports hw W V
  intro n d
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact jetComms_trace_zero (hWV n) d

end HigherReconstruction.Moser.InverseLimit
#print axioms HigherReconstruction.Moser.InverseLimit.multiply_cut
#print axioms HigherReconstruction.Moser.InverseLimit.unitWeight
#print axioms HigherReconstruction.Moser.InverseLimit.trunc_assemble
#print axioms HigherReconstruction.Moser.InverseLimit.JetTower.inverse_commutes
#print axioms HigherReconstruction.Moser.InverseLimit.JetTower.toEquiv
#print axioms HigherReconstruction.Moser.InverseLimit.JetTower.product
#print axioms HigherReconstruction.Moser.InverseLimit.JetTower.sum
#print axioms HigherReconstruction.Moser.InverseLimit.JetTower.smul
#print axioms HigherReconstruction.Moser.InverseLimit.JetTower.one
#print axioms HigherReconstruction.Moser.InverseLimit.JetTower.augmentation
#print axioms HigherReconstruction.Moser.InverseLimit.JetTower.bicontinuous
#print axioms HigherReconstruction.Moser.InverseLimit.JetTower.transports
#print axioms HigherReconstruction.Moser.InverseLimit.jetComms_trace_zero
#print axioms HigherReconstruction.Moser.InverseLimit.JetTower.transports_mod_jetComms
#print axioms HigherReconstruction.Moser.InverseLimit.compatible_of_step
