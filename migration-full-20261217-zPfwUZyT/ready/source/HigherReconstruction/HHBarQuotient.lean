import HigherReconstruction.HHBarSquare

/-!
# §4 (4.2): taking the unary quotient before tensor powers

The simple unit is not discarded informally. The differential and unary
Taylor map descend to actual quotients by the span of the suspended unit.
The unary map is a chain map by the arity-one A∞ identity. A coordinate
section identifies the associated graded pullback with precomposition by
the tensor powers of this quotient chain map on normalized cochains.
-/

namespace HigherReconstruction.HHBarMap

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect

variable {k A B R V : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]

theorem ext_letter {φ ψ : Letters k A →ₗ[k] V}
    (h : ∀ a, φ (Finsupp.single a 1) = ψ (Finsupp.single a 1)) : φ = ψ := by
  apply Finsupp.lhom_ext
  intro a r
  have e : Finsupp.single a r = r • Finsupp.single a (1:k) := by
    rw [Finsupp.smul_single', mul_one]
  rw [e,map_smul,map_smul,h]

noncomputable def unitLine (k : Type*) [Field k] (u : A) : Submodule k (Letters k A) :=
  Submodule.span k {Finsupp.single u 1}

abbrev Reduced (k : Type*) [Field k] (u : A) := Letters k A ⧸ unitLine k u

noncomputable def eraseUnit (u : A) : Letters k A →ₗ[k] Letters k A where
  toFun x := x.erase u
  map_add' x y := Finsupp.erase_add u x y
  map_smul' r x := by
    classical
    ext i
    simp only [Finsupp.erase_apply, Finsupp.smul_apply, RingHom.id_apply]
    split <;> simp

@[simp] theorem erase_same (u : A) :
    eraseUnit u (Finsupp.single u (1:k)) = 0 := Finsupp.erase_single

theorem erase_other {u a : A} (ne : u ≠ a) :
    eraseUnit u (Finsupp.single a (1:k)) = Finsupp.single a 1 := Finsupp.erase_single_ne ne

noncomputable def rep (u : A) : Reduced k u →ₗ[k] Letters k A :=
  (unitLine k u).liftQ (eraseUnit u) (by
    rw [unitLine, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, erase_same])

@[simp] theorem rep_mk (u : A) (x : Letters k A) :
    rep u ((unitLine k u).mkQ x) = eraseUnit u x := rfl

@[simp] theorem mk_rep (u : A) (x : Reduced k u) :
    (unitLine k u).mkQ (rep u x) = x := by
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    change (unitLine k u).mkQ (eraseUnit u y) = (unitLine k u).mkQ y
    have e : eraseUnit u y + Finsupp.single u (y u) = y := Finsupp.erase_add_single u y
    have z : (unitLine k u).mkQ (Finsupp.single u (y u)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, unitLine,
        Submodule.mem_span_singleton]
      exact ⟨y u, by rw [Finsupp.smul_single',mul_one]⟩
    have hh := congrArg (unitLine k u).mkQ e
    rwa [map_add,z,add_zero] at hh

theorem erase_diag_word (u : A) (w : List A) (absent : u ∉ w) :
    diagonal (eraseUnit u) (word (k:=k) w) = word w := by
  induction w with
  | nil => rw [word_nil, map_one]
  | cons a w ih =>
    have ne : u ≠ a := fun h => absent (List.mem_cons.mpr (.inl h))
    have hn : u ∉ w := fun h => absent (List.mem_cons.mpr (.inr h))
    have first : diagonal (eraseUnit u) (word (k:=k) [a]) = word [a] := by
      simp [diagonal_word,erase_other ne]
    change diagonal (eraseUnit u) (word (k:=k) ([a]++w)) = word ([a]++w)
    rw [word_append, map_mul, first, ih hn]

theorem erase_diag_normal {u : A} {φ : Words k A →ₗ[k] V}
    (norm : ∀ w, u ∈ w → φ (word w) = 0) :
    φ.comp (diagonal (eraseUnit u)).toLinearMap = φ := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  by_cases hw : u ∈ w
  · rw [diagonal_word, List.prod_eq_zero (List.mem_map.mpr ⟨u,hw,by simp⟩),
      map_zero,norm w hw]
  · rw [erase_diag_word u w hw]

noncomputable def reducedUnary {f : List A → Letters k B} {u : A} {v : B}
    (st : Strict u v f) : Reduced k u →ₗ[k] Reduced k v :=
  (unitLine k u).mapQ (unitLine k v) (unary f) (by
    rw [unitLine,Submodule.span_singleton_le_iff_mem,Submodule.mem_comap,unary_single,st.unit]
    exact Submodule.subset_span (by simp))

@[simp] theorem reducedUnary_mk {f : List A → Letters k B} {u : A} {v : B}
    (st : Strict u v f) (x : Letters k A) :
    reducedUnary st ((unitLine k u).mkQ x) = (unitLine k v).mkQ (unary f x) := rfl

/-- Evaluating the induced quotient map on actual letter representatives. -/
noncomputable def liftUnary {f : List A → Letters k B} {u : A} {v : B}
    (st : Strict u v f) : Letters k A →ₗ[k] Letters k B :=
  (rep v).comp ((reducedUnary st).comp (unitLine k u).mkQ)

theorem liftUnary_eq {f : List A → Letters k B} {u : A} {v : B}
    (st : Strict u v f) : liftUnary st = (eraseUnit v).comp (unary f) := by
  ext x
  simp only [liftUnary,LinearMap.comp_apply,reducedUnary_mk,rep_mk]

theorem quotient_diagonal {f : List A → Letters k B} {u : A} {v : B} (st : Strict u v f)
    {n : ℕ} {φ : Words k B →ₗ[k] V} (hφ : Fil n φ)
    (norm : ∀ w, v ∈ w → φ (word w) = 0)
    {x : Words k A} (hx : x ∈ Short k A (n+1)) :
    φ (expand f x) = φ (diagonal (liftUnary st) x) := by
  rw [diagonal_layer f hφ hx, liftUnary_eq, ← diagonal_comp, AlgHom.comp_apply]
  exact (LinearMap.congr_fun (erase_diag_normal norm) _).symm

/-- Pure tensor formula, including the empty tensor when n=0. -/
theorem quotient_tensor_power {f : List A → Letters k B} {u : A} {v : B} (st : Strict u v f)
    {n : ℕ} {φ : Words k B →ₗ[k] V} (hφ : Fil n φ)
    (norm : ∀ w, v ∈ w → φ (word w) = 0)
    (w : List A) (hw : w.length = n) :
    φ (expand f (word w)) =
      φ ((w.map (fun a => letter (rep v (reducedUnary st
        ((unitLine k u).mkQ (Finsupp.single a 1)))))).prod) := by
  rw [quotient_diagonal st hφ norm (word_short w (by omega)),diagonal_word]
  rfl

namespace Model
variable (M : Model k A R)

noncomputable def d₁ : Letters k A →ₗ[k] Letters k A := unary M.m

theorem b_letter : M.b.comp letter = letter.comp M.d₁ := by
  apply ext_letter
  intro a
  rw [LinearMap.comp_apply, letter_single, one_smul, LinearMap.comp_apply, d₁,
    unary_single, b, insertionBar_word]
  have sites : insertionSites [a] = [([], [a], [])] := rfl
  simp [sites,insertAt,degree,koszulSign,word_nil]

theorem corestrict_letter_id : (corestrict (k:=k) (A:=A)).comp letter = LinearMap.id := by
  apply ext_letter
  intro a
  simp [corestrict_word]

theorem expand_letter (f : List A → Letters k B) :
    (expand f).comp letter = letter.comp (unary f) := by
  apply ext_letter
  intro a
  simp

theorem d₁_sq : M.d₁.comp M.d₁ = 0 := by
  have sq : M.b.comp M.b = 0 := M.square
  have e : (corestrict.comp (M.b.comp M.b)).comp letter = 0 := by rw [sq]; simp
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, b_letter, ← LinearMap.comp_assoc _ _ M.b,
    b_letter] at e
  simpa only [← LinearMap.comp_assoc,corestrict_letter_id,LinearMap.id_comp] using e

theorem d₁_unary (N : Model k B R) {f : List A → Letters k B}
    (amap : N.b.comp (expand f) = (expand f).comp M.b) :
    N.d₁.comp (unary f) = (unary f).comp M.d₁ := by
  have h := congrArg (fun F : Words k A →ₗ[k] Words k B => corestrict.comp (F.comp letter)) amap
  simp only [LinearMap.comp_assoc, expand_letter,b_letter] at h
  simpa only [← LinearMap.comp_assoc, expand_letter,b_letter,corestrict_letter_id,
    LinearMap.id_comp] using h

noncomputable def reducedD : Reduced k M.u →ₗ[k] Reduced k M.u :=
  (unitLine k M.u).mapQ (unitLine k M.u) M.d₁ (by
    rw [unitLine,Submodule.span_singleton_le_iff_mem,Submodule.mem_comap,d₁,unary_single,M.unitUnary]
    exact Submodule.zero_mem _)

@[simp] theorem reducedD_mk (x : Letters k A) :
    M.reducedD ((unitLine k M.u).mkQ x) = (unitLine k M.u).mkQ (M.d₁ x) := rfl

theorem reducedD_sq : M.reducedD.comp M.reducedD = 0 := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    change (unitLine k M.u).mkQ ((M.d₁.comp M.d₁) y) = 0
    rw [M.d₁_sq,LinearMap.zero_apply,map_zero]

theorem reducedD_unary (N : Model k B R) {f : List A → Letters k B}
    (st : Strict M.u N.u f) (amap : N.b.comp (expand f) = (expand f).comp M.b) :
    N.reducedD.comp (reducedUnary st) = (reducedUnary st).comp M.reducedD := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    change (unitLine k N.u).mkQ ((N.d₁.comp (unary f)) y) =
      (unitLine k N.u).mkQ (((unary f).comp M.d₁) y)
    rw [M.d₁_unary N amap]

end Model

end HigherReconstruction.HHBarMap

#print axioms HigherReconstruction.HHBarMap.Model.reducedD_unary
#print axioms HigherReconstruction.HHBarMap.quotient_tensor_power
