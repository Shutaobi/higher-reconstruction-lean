import HigherReconstruction.BarStageRestriction
import HigherReconstruction.BarNormalizedDefect

/-!
# A single actual normalized correction in Lemma 4.5

The correction lives in the honest submodule of Taylor coefficient
arrays of weight q and suspended degree zero, with no unit or nullary
entry. The boundary is the signed word boundary already checked by
BarBianchi/BarVariation, not a hypothesis named "variation". A primitive
in these coordinates yields a chain map, and translated primitives form
the usual affine fiber under the concrete closed-correction submodule.
-/

namespace HigherReconstruction.BarConcreteLifting

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarStageRestriction
  HigherReconstruction.BarNormalizedDefect

variable {k A B : Type*} [Field k]

abbrev Arrays (k A B : Type*) [Field k] := List A → Letters k B

/-- The actual space of allowable degree-zero corrections. The
nullary entry is pinned to zero: expand would otherwise forget it. -/
def Corrections (k : Type*) [Field k] (g : A → ℤ) (h : B → ℤ) (q : ℤ) (u : A) :
    Submodule k (Arrays k A B) where
  carrier := {t | t [] = 0 ∧ (∀ w, u ∈ w → t w = 0) ∧
    ∀ w b, (h b ≠ q ∨ h b ≠ degree g w) → t w b = 0}
  zero_mem' := ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨?_,?_,?_⟩
    · simp [hx.1,hy.1]
    · intro w hw
      simp [hx.2.1 w hw,hy.2.1 w hw]
    · intro w b hb
      simp [hx.2.2 w b hb,hy.2.2 w b hb]
  smul_mem' := by
    intro a x hx
    refine ⟨?_,?_,?_⟩
    · simp [hx.1]
    · intro w hw
      simp [hx.2.1 w hw]
    · intro w b hb
      simp [Finsupp.smul_apply,hx.2.2 w b hb]

theorem correction_empty {g : A → ℤ} {h : B → ℤ} {q : ℤ} {u : A}
    (t : Corrections k g h q u) : t.val [] = 0 := t.property.1

theorem correction_unit {g : A → ℤ} {h : B → ℤ} {q : ℤ} {u : A}
    (t : Corrections k g h q u) (w : List A) (uw : u ∈ w) : t.val w = 0 :=
  t.property.2.1 w uw

theorem correction_weight {g : A → ℤ} {h : B → ℤ} {q : ℤ} {u : A}
    (t : Corrections k g h q u) {w : List A} {b : B} (hb : b ∈ (t.val w).support) :
    h b = q ∧ h b = degree g w := by
  have nz := Finsupp.mem_support_iff.mp hb
  constructor
  · by_contra ne
    exact nz (t.property.2.2 w b (.inl ne))
  · by_contra ne
    exact nz (t.property.2.2 w b (.inr ne))

private theorem weight_add (g : A → ℤ) (h : B → ℤ) (f t : Arrays k A B)
    (hf : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (ht : ∀ w, w ≠ [] → ∀ b ∈ (t w).support, h b = degree g w)
    (w : List A) (hw : w ≠ []) (b : B) (hb : b ∈ ((f+t) w).support) :
    h b = degree g w := by
  by_cases z : b ∈ (f w).support
  · exact hf w hw b z
  · apply ht w hw b
    apply Finsupp.mem_support_iff.mpr
    have nz := Finsupp.mem_support_iff.mp hb
    simpa [Finsupp.notMem_support_iff.mp z] using nz

private theorem weight_sub (g : A → ℤ) (h : B → ℤ) (f t : Arrays k A B)
    (hf : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (ht : ∀ w, w ≠ [] → ∀ b ∈ (t w).support, h b = degree g w)
    (w : List A) (hw : w ≠ []) (b : B) (hb : b ∈ ((f-t) w).support) :
    h b = degree g w := by
  by_cases z : b ∈ (f w).support
  · exact hf w hw b z
  · apply ht w hw b
    apply Finsupp.mem_support_iff.mpr
    have nz := Finsupp.mem_support_iff.mp hb
    simpa [Finsupp.notMem_support_iff.mp z] using nz

private theorem word_ext {M : Type*} [AddCommGroup M] [Module k M]
    {f g : Words k A →ₗ[k] M} (basis : ∀ w, f (word w) = g (word w)) : f = g := by
  apply Finsupp.lhom_ext
  intro i r
  have h : (MonoidAlgebra.single i r : Words k A) = r • word (FreeMonoid.toList i) := by
    unfold word
    have he : FreeMonoid.ofList (FreeMonoid.toList i) = i := rfl
    rw [he,MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  change f (MonoidAlgebra.single i r) = g (MonoidAlgebra.single i r)
  rw [h,map_smul,map_smul,basis]

section Stage

variable (g : A → ℤ) (h : B → ℤ) (q : ℤ) (u : A)
variable (ops : Arrays k A A) (ops' : Arrays k B B) (f : Arrays k A B)

/-- The genuine projected commutator of the zero-on-q starting map. -/
noncomputable def obstruction : Arrays k A B :=
  layerCochain h q (zeroLift h q f) (insertionBar g ops) (insertionBar h ops')

/-- The concrete signed degree-zero boundary restricted to
the actual normalized corrections. -/
noncomputable def correctionDelta : Corrections k g h q u →ₗ[k] Arrays k A B :=
  (linearized (corestrict.comp (insertionBar h ops')) h (insertionBar g ops)
    (truncateTaylor h (q+1) f)).comp (Corrections k g h q u).subtype

theorem delta_is_suspended (t : Corrections k g h q u) :
    correctionDelta g h q u ops ops' f t =
      suspensionBoundary 0 (corestrict.comp (insertionBar h ops')) h
        (insertionBar g ops) (truncateTaylor h (q+1) f) t.val :=
  (zero_boundary_is_variation _ _ _ _ _).symm

/-- A genuine primitive of the *negative* defect, in the preceding
concrete suspended coordinates. This is not yet produced by HH
vanishing in this module. -/
abbrev Primitives :=
  {t : Corrections k g h q u //
    correctionDelta g h q u ops ops' f t = -obstruction g h q ops ops' f}

private theorem operation_projection (h : B → ℤ) (ops' : Arrays k B B)
    (w : List B) :
    (corestrict.comp (insertionBar h ops')) (word w) =
      match w with | [] => 0 | b :: r => ops' (b::r) := by
  rw [corestrict_insertion,taylor_word]
  cases w <;> rfl

private theorem project_degree_one
    (one' : ∀ w, w ≠ [] → ∀ a ∈ (ops' w).support, h a = degree h w + 1) :
    ∀ w a, a ∈ ((corestrict.comp (insertionBar h ops')) (word w)).support →
      h a = degree h w + 1 := by
  intro w a hb
  rw [operation_projection] at hb
  cases w with
  | nil => simp at hb
  | cons b r => exact one' _ (by simp) a hb

private theorem project_unary_zero (min' : ∀ a, ops' [a] = 0) :
    ∀ a, (corestrict.comp (insertionBar h ops')) (word [a]) = 0 := by
  intro a
  rw [operation_projection]
  exact min' a

private theorem uncurved_insertion (g : A → ℤ) (ops : Arrays k A A) :
    insertionBar g ops 1 = 0 := by
  rw [insertion_eq_marked,marked_one]

theorem corrected_grade
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (t : Corrections k g h q u) (w : List A) (hw : w ≠ []) (b : B)
    (hb : b ∈ ((truncateTaylor h (q+1) f+t.val) w).support) : h b = degree g w :=
  weight_add g h _ _ (truncateTaylor_grade g h (q+1) f grade)
    (fun _ _ _ hb => (correction_weight t hb).2) w hw b hb

/-- The genuine defect of the corrected full map equals the old
omitted obstruction plus the actual differential of the correction.
The projection, rather than membership in an abstract fiber, is
checked on every real basis word. -/
theorem corrected_defect_eq
    (deep : q ≤ -2)
    (all : ∀ a, g a ≤ -1) (all' : ∀ a, h a ≤ -1) (bottom : ∀ a, q ≤ h a)
    (min : ∀ a, ops [a] = 0) (min' : ∀ a, ops' [a] = 0)
    (one : ∀ w, w ≠ [] → ∀ a ∈ (ops w).support, g a = degree g w + 1)
    (one' : ∀ w, w ≠ [] → ∀ a ∈ (ops' w).support, h a = degree h w + 1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (compat : ∀ w, Retained g (q+1) w →
      barOnStage h (q+1) ops' (zeroLift h q f (word w)) =
        zeroLift h q f (barOnStage g (q+1) ops (word w)))
    (t : Corrections k g h q u) :
    (fun w => corestrict (defect (expand (truncateTaylor h (q+1) f+t.val))
      (insertionBar g ops) (insertionBar h ops') (word w))) =
      obstruction g h q ops ops' f + correctionDelta g h q u ops ops' f t := by
  have lower := zeroLift_lower_defect g h q ops ops' f all all' bottom min min' one one' grade compat
  have var := projected_variation h q deep all' bottom (insertionBar g ops) (insertionBar h ops')
    (project_degree_one h ops' one') (project_unary_zero h ops' min')
    (truncateTaylor h (q+1) f) t.val (fun _ _ hh => (correction_weight t hh).1.le)
  funext w
  have v := congrFun var w
  change corestrict (defect (expand (truncateTaylor h (q+1) f+t.val))
      (insertionBar g ops) (insertionBar h ops') (word w)) -
    corestrict (defect (zeroLift h q f) (insertionBar g ops) (insertionBar h ops') (word w)) =
      correctionDelta g h q u ops ops' f t w at v
  have l := omitted_corestrict (keepLayer h q) lower w
  change obstruction g h q ops ops' f w =
      corestrict (defect (zeroLift h q f) (insertionBar g ops) (insertionBar h ops') (word w)) at l
  rw [← l] at v
  exact (sub_eq_iff_eq_add.mp v).trans (add_comm _ _)

theorem corrected_chain_iff
    (deep : q ≤ -2)
    (all : ∀ a, g a ≤ -1) (all' : ∀ a, h a ≤ -1) (bottom : ∀ a, q ≤ h a)
    (min : ∀ a, ops [a] = 0) (min' : ∀ a, ops' [a] = 0)
    (one : ∀ w, w ≠ [] → ∀ a ∈ (ops w).support, g a = degree g w + 1)
    (one' : ∀ w, w ≠ [] → ∀ a ∈ (ops' w).support, h a = degree h w + 1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (compat : ∀ w, Retained g (q+1) w →
      barOnStage h (q+1) ops' (zeroLift h q f (word w)) =
        zeroLift h q f (barOnStage g (q+1) ops (word w)))
    (t : Corrections k g h q u) :
    (insertionBar h ops').comp (expand (truncateTaylor h (q+1) f+t.val)) =
      (expand (truncateTaylor h (q+1) f+t.val)).comp (insertionBar g ops) ↔
      correctionDelta g h q u ops ops' f t = -obstruction g h q ops ops' f := by
  rw [← corestrict_defect_iff _ g h (corrected_grade g h q u f grade t)
    (insertion_odd g ops) (insertion_odd h ops')]
  have v := corrected_defect_eq g h q u ops ops' f deep all all' bottom min min' one one'
    grade compat t
  constructor
  · intro e
    have hz : obstruction g h q ops ops' f + correctionDelta g h q u ops ops' f t = 0 := by
      funext w
      rw [← congrFun v w]
      exact LinearMap.congr_fun e (word w)
    exact eq_neg_of_add_eq_zero_right hz
  · intro e
    apply word_ext
    intro w
    exact (congrFun v w).trans (by rw [e,add_neg_cancel]; rfl)


private theorem base_normalized (norm : Normalized u f) :
    Normalized u (truncateTaylor h (q+1) f) := by
  intro w uw lw
  rw [truncateTaylor,norm w uw lw,map_zero]

private theorem base_unit (u' : B) (deep : q ≤ -2) (uDegree : h u' = -1)
    (funit : f [u] = Finsupp.single u' 1) :
    truncateTaylor h (q+1) f [u] = Finsupp.single u' 1 := by
  rw [truncateTaylor,funit]
  apply letterCut_fixed
  intro a ha
  have eq := ((Finsupp.mem_support_single a u' (1:k)).mp ha).1
  rw [eq,uDegree]
  omega

/-- The obstruction reached by the actual lower-stage calculation
is simultaneously normalized and closed in the signed word
complex. No external cohomology group intervenes in this conclusion. -/
theorem obstruction_normalized_cocycle
    (u' : B) (deep : q ≤ -2)
    (all : ∀ a, g a ≤ -1) (all' : ∀ a, h a ≤ -1) (bottom : ∀ a, q ≤ h a)
    (mu : UnitOps g u ops) (mu' : UnitOps h u' ops')
    (one : ∀ w, w ≠ [] → ∀ a ∈ (ops w).support, g a = degree g w + 1)
    (one' : ∀ w, w ≠ [] → ∀ a ∈ (ops' w).support, h a = degree h w + 1)
    (sq : (insertionBar g ops).comp (insertionBar g ops) = 0)
    (sq' : (insertionBar h ops').comp (insertionBar h ops') = 0)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (norm : Normalized u f) (funit : f [u] = Finsupp.single u' 1)
    (compat : ∀ w, Retained g (q+1) w →
      barOnStage h (q+1) ops' (zeroLift h q f (word w)) =
        zeroLift h q f (barOnStage g (q+1) ops (word w))) :
    Normalized u (obstruction g h q ops ops' f) ∧
      suspensionBoundary 1 (corestrict.comp (insertionBar h ops')) h
        (insertionBar g ops) (truncateTaylor h (q+1) f) (obstruction g h q ops ops' f) = 0 := by
  constructor
  · intro w uw _
    have e := defect_unit_zero h g ops ops' u u' mu mu' (truncateTaylor h (q+1) f)
      (base_unit h q u f u' deep mu'.degree_unit funit) (base_normalized h q u f norm)
      (truncateTaylor_grade g h (q+1) f grade) w uw
    change corestrict (defect (zeroLift h q f) (insertionBar g ops) (insertionBar h ops') (word w)) = 0 at e
    rw [obstruction,layerCochain,e,map_zero]
  · exact obstruction_cocycle h q bottom g all (insertionBar g ops) (insertionBar h ops')
      (project_degree_one h ops' one') (project_unary_zero h ops' mu'.unary_zero)
      (truncateTaylor h (q+1) f) (truncateTaylor_grade g h (q+1) f grade)
      (insertion_odd g ops) (insertion_odd h ops')
      (uncurved_insertion g ops) (uncurved_insertion h ops') sq sq'
      (zeroLift_lower_defect g h q ops ops' f all all' bottom mu.unary_zero mu'.unary_zero
        one one' grade compat)

/-- A literal normalized, coaugmented (nullary-zero) Taylor lift
over the given lower map, not an abstract obstruction problem.
Its actual coalgebra map is `expand coefficients`. -/
structure IsStrictLift (u' : B) (coefficients : Arrays k A B) : Prop where
  empty : coefficients [] = 0
  normalized : Normalized u coefficients
  unit : coefficients [u] = Finsupp.single u' 1
  grade : ∀ w, w ≠ [] → ∀ b ∈ (coefficients w).support, h b = degree g w
  lower : (stage h (q+1)).comp (expand coefficients) = zeroLift h q f
  chain : (insertionBar h ops').comp (expand coefficients) =
    (expand coefficients).comp (insertionBar g ops)

theorem corrected_lower (t : Corrections k g h q u) :
    (stage h (q+1)).comp (expand (truncateTaylor h (q+1) f+t.val)) = zeroLift h q f := by
  rw [correction_projects_same h q _ _ (fun _ _ hb => (correction_weight t hb).1)]
  exact zeroLift_projects h q f

/-- Inserting the explicit primitive gives a strict unital bar
chain map with exactly the original lower map. -/
theorem primitive_yields_lift
    (u' : B) (deep : q ≤ -2)
    (all : ∀ a, g a ≤ -1) (all' : ∀ a, h a ≤ -1) (bottom : ∀ a, q ≤ h a)
    (mu : UnitOps g u ops) (mu' : UnitOps h u' ops')
    (one : ∀ w, w ≠ [] → ∀ a ∈ (ops w).support, g a = degree g w + 1)
    (one' : ∀ w, w ≠ [] → ∀ a ∈ (ops' w).support, h a = degree h w + 1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (empty : f [] = 0) (norm : Normalized u f) (funit : f [u] = Finsupp.single u' 1)
    (compat : ∀ w, Retained g (q+1) w →
      barOnStage h (q+1) ops' (zeroLift h q f (word w)) =
        zeroLift h q f (barOnStage g (q+1) ops (word w)))
    (p : Primitives g h q u ops ops' f) :
    IsStrictLift g h q u ops ops' f u' (truncateTaylor h (q+1) f+p.val.val) := by
  refine ⟨?_,?_,?_,corrected_grade g h q u f grade p.val,corrected_lower g h q u f p.val,?_⟩
  · simp [truncateTaylor,empty,correction_empty p.val]
  · intro w uw len
    rw [Pi.add_apply,correction_unit p.val w uw,add_zero]
    exact base_normalized h q u f norm w uw len
  · rw [Pi.add_apply,correction_unit p.val [u] (by simp),add_zero]
    exact base_unit h q u f u' deep mu'.degree_unit funit
  · exact (corrected_chain_iff g h q u ops ops' f deep all all' bottom mu.unary_zero mu'.unary_zero
      one one' grade compat p.val).mpr p.property

/-- The construction lives on the actual retained P_n words;
the corrected expansion both factors through the source truncation
and gives a chain map for the restricted bar differentials. -/
theorem strict_lift_descends
    (u' : B) (all : ∀ a, g a ≤ -1) (all' : ∀ a, h a ≤ -1) (bottom : ∀ a, q ≤ h a)
    (mu : UnitOps g u ops) (mu' : UnitOps h u' ops')
    (one : ∀ w, w ≠ [] → ∀ a ∈ (ops w).support, g a = degree g w + 1)
    (one' : ∀ w, w ≠ [] → ∀ a ∈ (ops' w).support, h a = degree h w + 1)
    (c : Arrays k A B) (lift : IsStrictLift g h q u ops ops' f u' c) :
    (expand c).comp (stage g q) = expand c ∧ Coal (expand c) ∧
      (barOnStage h q ops').comp (expand c) = (expand c).comp (barOnStage g q ops) :=
  ⟨taylor_factors g h q c all bottom lift.grade,expand_is_coalgebra c,
    chain_factors_stage g h q ops ops' c all all' bottom mu.unary_zero mu'.unary_zero
      one one' lift.grade lift.chain⟩

/-- Every actual lift with the specified lower map differs from
the zero-on-q lift by an allowable correction. The proof reads the
actual coalgebra projection on cogenerators. -/
noncomputable def differenceCorrection
    (u' : B) (deep : q ≤ -2) (bottom : ∀ a, q ≤ h a) (uDegree : h u' = -1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (empty : f [] = 0) (norm : Normalized u f) (funit : f [u] = Finsupp.single u' 1)
    (c : Arrays k A B) (lift : IsStrictLift g h q u ops ops' f u' c) :
    Corrections k g h q u := by
  let base := truncateTaylor h (q+1) f
  have emp : base [] = 0 := by simp [base,truncateTaylor,empty]
  have eq := lift.lower
  rw [stage_expand] at eq
  change expand (truncateTaylor h (q+1) c) = expand base at eq
  have tays := congrArg ((corestrict (k:=k) (A:=B)).comp) eq
  rw [corestrict_expand,corestrict_expand] at tays
  have read : ∀ w, letterCut h (q+1) (c w) = base w := by
    intro w
    have atw := LinearMap.congr_fun tays (word w)
    rw [taylor_word,taylor_word] at atw
    cases w with
    | nil => rw [lift.empty,emp,map_zero]
    | cons a w => exact atw
  refine ⟨c-base,?_,?_,?_⟩
  · simp [lift.empty,emp]
  · intro w uw
    change c w - truncateTaylor h (q+1) f w = 0
    by_cases len : 2 ≤ w.length
    · rw [lift.normalized w uw len,base_normalized h q u f norm w uw len,sub_self]
    · have pos := List.length_pos_of_mem uw
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show w.length = 1 by omega)
      have e : a = u := (List.mem_singleton.mp uw).symm
      subst a
      rw [lift.unit,base_unit h q u f u' deep uDegree funit,sub_self]
  · intro w b hb
    change (c w - base w) b = 0
    by_contra notzero
    have hb' : b ∈ ((c-base) w).support := Finsupp.mem_support_iff.mpr notzero
    have wn : w ≠ [] := by
      intro w0
      subst w
      rw [lift.empty,emp,sub_self,Finsupp.zero_apply] at notzero
      exact notzero rfl
    have dw := weight_sub g h c base lift.grade (truncateTaylor_grade g h (q+1) f grade) w wn b hb'
    have eq : letterCut h (q+1) ((c-base) w) = 0 := by
      change letterCut h (q+1) (c w-base w) = 0
      rw [map_sub,read,letterCut_fixed h (q+1) (base w)
        (fun a ha => (letterCut_support h (q+1) (f w) ha).2),sub_self]
    have low : h b < q+1 := by
      by_contra hh
      have val := congrArg (fun d : Letters k B => d b) eq
      change letterCut h (q+1) ((c-base) w) b = 0 at val
      rw [letterCut_apply,if_pos (le_of_not_gt hh)] at val
      exact notzero val
    have q₀ := bottom b
    have eb : h b = q := by omega
    rcases hb with bad | bad
    · exact bad eb
    · exact bad dw


abbrev StrictLifts (u' : B) :=
  {c : Arrays k A B // IsStrictLift g h q u ops ops' f u' c}

/-- The stricter form of agreement on the lower diagram, with the
actual source projection included. -/
theorem strict_lift_lower_diagram
    (u' : B) (all : ∀ a, g a ≤ -1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (c : Arrays k A B) (lift : IsStrictLift g h q u ops ops' f u' c) :
    (stage h (q+1)).comp (expand c) = (zeroLift h q f).comp (stage g (q+1)) := by
  rw [lift.lower]
  exact (expand_stage_factor g (q+1) _ (taylor_weight_drop g h (q+1) f all grade)).symm

/-- Coordinate classification: every lift is uniquely the zero
section plus a concrete primitive of the negative omitted defect. -/
noncomputable def primitivesEquivLifts
    (u' : B) (deep : q ≤ -2)
    (all : ∀ a, g a ≤ -1) (all' : ∀ a, h a ≤ -1) (bottom : ∀ a, q ≤ h a)
    (mu : UnitOps g u ops) (mu' : UnitOps h u' ops')
    (one : ∀ w, w ≠ [] → ∀ a ∈ (ops w).support, g a = degree g w + 1)
    (one' : ∀ w, w ≠ [] → ∀ a ∈ (ops' w).support, h a = degree h w + 1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (empty : f [] = 0) (norm : Normalized u f) (funit : f [u] = Finsupp.single u' 1)
    (compat : ∀ w, Retained g (q+1) w →
      barOnStage h (q+1) ops' (zeroLift h q f (word w)) =
        zeroLift h q f (barOnStage g (q+1) ops (word w))) :
    Primitives g h q u ops ops' f ≃ StrictLifts g h q u ops ops' f u' where
  toFun p := ⟨truncateTaylor h (q+1) f+p.val.val,
    primitive_yields_lift g h q u ops ops' f u' deep all all' bottom mu mu' one one'
      grade empty norm funit compat p⟩
  invFun c := by
    let diff := differenceCorrection g h q u ops ops' f u' deep bottom mu'.degree_unit grade empty norm
      funit c.val c.property
    refine ⟨diff,?_⟩
    apply (corrected_chain_iff g h q u ops ops' f deep all all' bottom mu.unary_zero mu'.unary_zero
      one one' grade compat diff).mp
    have eq : truncateTaylor h (q+1) f+diff.val = c.val := by
      change truncateTaylor h (q+1) f+(c.val-truncateTaylor h (q+1) f) = c.val
      abel
    rw [eq]
    exact c.property.chain
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    change ((truncateTaylor h (q+1) f+p.val.val)-truncateTaylor h (q+1) f) = p.val.val
    abel
  right_inv c := by
    apply Subtype.ext
    change truncateTaylor h (q+1) f+(c.val-truncateTaylor h (q+1) f) = c.val
    abel

/-- The closed corrections are the kernel of the actual degree-zero
boundary on the normalized, homogeneous, q-supported submodule. -/
noncomputable abbrev ClosedCorrections :=
  LinearMap.ker (correctionDelta g h q u ops ops' f)

/-- Choosing one primitive identifies the entire affine fiber with
the closed corrections by actual addition and subtraction. -/
noncomputable def primitiveTranslate (origin : Primitives g h q u ops ops' f) :
    ClosedCorrections g h q u ops ops' f ≃ Primitives g h q u ops ops' f where
  toFun t := ⟨origin.val+t.val,by
    rw [map_add,origin.property,LinearMap.mem_ker.mp t.property,add_zero]⟩
  invFun t := ⟨t.val-origin.val,LinearMap.mem_ker.mpr (by
    rw [map_sub,t.property,origin.property,sub_self])⟩
  left_inv t := by
    apply Subtype.ext
    change origin.val+t.val-origin.val = t.val
    abel
  right_inv t := by
    apply Subtype.ext
    change origin.val+(t.val-origin.val) = t.val
    abel

/-- A simply transitive translation parameterization of *all*
strict-unital bar lifts, based at a specific realized primitive. -/
noncomputable def liftTranslate
    (u' : B) (deep : q ≤ -2)
    (all : ∀ a, g a ≤ -1) (all' : ∀ a, h a ≤ -1) (bottom : ∀ a, q ≤ h a)
    (mu : UnitOps g u ops) (mu' : UnitOps h u' ops')
    (one : ∀ w, w ≠ [] → ∀ a ∈ (ops w).support, g a = degree g w + 1)
    (one' : ∀ w, w ≠ [] → ∀ a ∈ (ops' w).support, h a = degree h w + 1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (empty : f [] = 0) (norm : Normalized u f) (funit : f [u] = Finsupp.single u' 1)
    (compat : ∀ w, Retained g (q+1) w →
      barOnStage h (q+1) ops' (zeroLift h q f (word w)) =
        zeroLift h q f (barOnStage g (q+1) ops (word w)))
    (origin : Primitives g h q u ops ops' f) :
    ClosedCorrections g h q u ops ops' f ≃ StrictLifts g h q u ops ops' f u' :=
  (primitiveTranslate g h q u ops ops' f origin).trans
    (primitivesEquivLifts g h q u ops ops' f u' deep all all' bottom mu mu' one one'
      grade empty norm funit compat)

/-- The affine difference is a genuine closed cochain. Its unary
value is exactly the difference of the two actual unary maps.
In particular this applies on weight-q input letters. -/
theorem primitive_unary_difference (p₁ p₂ : Primitives g h q u ops ops' f) (a : A) :
    (p₂.val-p₁.val : Corrections k g h q u) ∈ LinearMap.ker (correctionDelta g h q u ops ops' f) ∧
      (p₂.val-p₁.val : Corrections k g h q u).val [a] =
        corestrict (expand (truncateTaylor h (q+1) f+p₂.val.val) (word [a])) -
          corestrict (expand (truncateTaylor h (q+1) f+p₁.val.val) (word [a])) := by
  constructor
  · exact LinearMap.mem_ker.mpr (by rw [map_sub,p₂.property,p₁.property,sub_self])
  · have t₂ := LinearMap.congr_fun (corestrict_expand (truncateTaylor h (q+1) f+p₂.val.val)) (word [a])
    have t₁ := LinearMap.congr_fun (corestrict_expand (truncateTaylor h (q+1) f+p₁.val.val)) (word [a])
    simp only [LinearMap.comp_apply,taylor_word] at t₂ t₁
    rw [t₂,t₁]
    change p₂.val.val [a]-p₁.val.val [a] =
      truncateTaylor h (q+1) f [a]+p₂.val.val [a]-(truncateTaylor h (q+1) f [a]+p₁.val.val [a])
    abel


/-- Actual translation of a primitive by a closed normalized
correction. The equations below certify the additive action, not
only an unstructured bijection of sets. -/
noncomputable def addClosed (z : ClosedCorrections g h q u ops ops' f)
    (p : Primitives g h q u ops ops' f) : Primitives g h q u ops ops' f :=
  primitiveTranslate g h q u ops ops' f p z

theorem addClosed_zero (p : Primitives g h q u ops ops' f) :
    addClosed g h q u ops ops' f 0 p = p := by
  apply Subtype.ext
  change p.val+(0 : Corrections k g h q u) = p.val
  rw [add_zero]

theorem addClosed_add (z₁ z₂ : ClosedCorrections g h q u ops ops' f)
    (p : Primitives g h q u ops ops' f) :
    addClosed g h q u ops ops' f (z₁+z₂) p =
      addClosed g h q u ops ops' f z₁ (addClosed g h q u ops ops' f z₂ p) := by
  apply Subtype.ext
  change p.val+(z₁.val+z₂.val) = (p.val+z₂.val)+z₁.val
  abel

theorem addClosed_unique (p₁ p₂ : Primitives g h q u ops ops' f) :
    ∃! z : ClosedCorrections g h q u ops ops' f, addClosed g h q u ops ops' f z p₁ = p₂ := by
  let E := primitiveTranslate g h q u ops ops' f p₁
  exact ⟨E.symm p₂,E.apply_symm_apply _,fun z hz => E.injective (hz.trans (E.apply_symm_apply _).symm)⟩

/-- A primitive in the literal p=0 signed boundary is precisely
usable by the constructed strict lift. -/
noncomputable def primitiveOfBoundary (t : Corrections k g h q u)
    (actual : suspensionBoundary 0 (corestrict.comp (insertionBar h ops')) h
        (insertionBar g ops) (truncateTaylor h (q+1) f) t.val = -obstruction g h q ops ops' f) :
    Primitives g h q u ops ops' f :=
  ⟨t,(delta_is_suspended g h q u ops ops' f t).trans actual⟩


end Stage

private theorem insertion_word_grade (g : A → ℤ) (ops : Arrays k A A)
    (one : ∀ w, w ≠ [] → ∀ a ∈ (ops w).support, g a = degree g w + 1)
    (w : List A) : insertionBar g ops (word w) ∈ Homogeneous k g (degree g w+1) := by
  rw [insertionBar_word]
  have each : ∀ s ∈ insertionSites w, insertAt g ops s ∈ Homogeneous k g (degree g w+1) := by
    intro ⟨l,U,r⟩ hi
    obtain ⟨flat,hn⟩ := mem_insertionSites.mp hi
    have pr := grade_mul (grade_mul (word_grade (k:=k) g l) (letter_grade (one U hn)))
      (word_grade (k:=k) g r)
    have d : degree g l + (degree g U+1) + degree g r = degree g w+1 := by
      rw [← flat,degree_append,degree_append]
      omega
    rw [d] at pr
    exact (Homogeneous k g _).smul_mem _ pr
  generalize insertionSites w = l at each ⊢
  induction l with
  | nil => simp
  | cons s l ih =>
    exact (Homogeneous k g _).add_mem (each s List.mem_cons_self)
      (ih fun s hs => each s (List.mem_cons_of_mem _ hs))

private theorem homogeneous_map (g : A → ℤ) (h : B → ℤ) (shift j : ℤ)
    (L : Words k A →ₗ[k] Words k B)
    (basis : ∀ w, L (word w) ∈ Homogeneous k h (degree g w+shift))
    (x : Words k A) (hx : x ∈ Homogeneous k g j) :
    L x ∈ Homogeneous k h (j+shift) := by
  apply map_mem_of_single L x
  intro i hi
  have d : degree g (FreeMonoid.toList i) = j := (Finsupp.mem_supported k x).mp hx hi
  change L (word (FreeMonoid.toList i)) ∈ _
  rw [← d]
  exact basis _

private theorem corestrict_weight {h : B → ℤ} {j : ℤ} {x : Words k B}
    (hx : x ∈ Homogeneous k h j) {b : B} (hb : b ∈ (corestrict x).support) : h b = j := by
  have nz := Finsupp.mem_support_iff.mp hb
  rw [corestrict_coeff,coeff_eval] at nz
  have hw := (Finsupp.mem_supported k x).mp hx (Finsupp.mem_support_iff.mpr nz)
  change degree h [b] = j at hw
  simpa [degree] using hw

/-- The ACTUAL defect coefficient has suspended degree one, not only
a degree-one formal symbol used by the projected formula. -/
theorem obstruction_degree_one (g : A → ℤ) (h : B → ℤ) (q : ℤ)
    (ops : Arrays k A A) (ops' : Arrays k B B) (f : Arrays k A B)
    (one : ∀ w, w ≠ [] → ∀ a ∈ (ops w).support, g a = degree g w + 1)
    (one' : ∀ w, w ≠ [] → ∀ a ∈ (ops' w).support, h a = degree h w + 1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (w : List A) (b : B) (hb : b ∈ (obstruction g h q ops ops' f w).support) :
    h b = q ∧ h b = degree g w+1 := by
  refine ⟨layerCochain_support h q _ _ _ w b hb,?_⟩
  let tay := truncateTaylor h (q+1) f
  have fgrade : ∀ v, expand tay (word v) ∈ Homogeneous k h (degree g v) :=
    expand_word_grade tay g h (truncateTaylor_grade g h (q+1) f grade)
  have l := homogeneous_map h h 1 (degree g w) (insertionBar h ops')
    (insertion_word_grade h ops' one') (expand tay (word w)) (fgrade w)
  have r := homogeneous_map g h 0 (degree g w+1) (expand tay)
    (fun v => by simpa only [add_zero] using fgrade v)
    (insertionBar g ops (word w)) (insertion_word_grade g ops one w)
  simp only [add_zero] at r
  have H : defect (zeroLift h q f) (insertionBar g ops) (insertionBar h ops') (word w) ∈
      Homogeneous k h (degree g w+1) := (Homogeneous k h _).sub_mem l r
  apply corestrict_weight H
  have nz := Finsupp.mem_support_iff.mp hb
  apply Finsupp.mem_support_iff.mpr
  intro z
  apply nz
  classical
  change (Finsupp.filter (fun a => (!(keepLayer h q a)) = true)
    (corestrict (defect (zeroLift h q f) (insertionBar g ops) (insertionBar h ops') (word w)))) b = 0
  rw [Finsupp.filter_apply,z]
  split <;> rfl

theorem obstruction_arity_bound (g : A → ℤ) (h : B → ℤ) (q : ℤ)
    (ops : Arrays k A A) (ops' : Arrays k B B) (f : Arrays k A B)
    (all : ∀ a, g a ≤ -1)
    (one : ∀ w, w ≠ [] → ∀ a ∈ (ops w).support, g a = degree g w + 1)
    (one' : ∀ w, w ≠ [] → ∀ a ∈ (ops' w).support, h a = degree h w + 1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (w : List A) (nonzero : obstruction g h q ops ops' f w ≠ 0) :
    (w.length:ℤ) ≤ 1-q := by
  obtain ⟨b,hb⟩ := Finsupp.support_nonempty_iff.mpr nonzero
  obtain ⟨weight,deg⟩ := obstruction_degree_one g h q ops ops' f one one' grade w b hb
  have d := degree_le_length g all w
  omega

end HigherReconstruction.BarConcreteLifting

#print axioms HigherReconstruction.BarConcreteLifting.correction_weight
#print axioms HigherReconstruction.BarConcreteLifting.delta_is_suspended
#print axioms HigherReconstruction.BarConcreteLifting.corrected_defect_eq
#print axioms HigherReconstruction.BarConcreteLifting.corrected_chain_iff
#print axioms HigherReconstruction.BarConcreteLifting.obstruction_normalized_cocycle
#print axioms HigherReconstruction.BarConcreteLifting.obstruction_degree_one
#print axioms HigherReconstruction.BarConcreteLifting.obstruction_arity_bound
#print axioms HigherReconstruction.BarConcreteLifting.corrected_lower
#print axioms HigherReconstruction.BarConcreteLifting.primitive_yields_lift
#print axioms HigherReconstruction.BarConcreteLifting.strict_lift_descends
#print axioms HigherReconstruction.BarConcreteLifting.strict_lift_lower_diagram
#print axioms HigherReconstruction.BarConcreteLifting.differenceCorrection
#print axioms HigherReconstruction.BarConcreteLifting.primitivesEquivLifts
#print axioms HigherReconstruction.BarConcreteLifting.primitiveTranslate
#print axioms HigherReconstruction.BarConcreteLifting.liftTranslate
#print axioms HigherReconstruction.BarConcreteLifting.addClosed_zero
#print axioms HigherReconstruction.BarConcreteLifting.addClosed_add
#print axioms HigherReconstruction.BarConcreteLifting.addClosed_unique
#print axioms HigherReconstruction.BarConcreteLifting.primitiveOfBoundary
#print axioms HigherReconstruction.BarConcreteLifting.primitive_unary_difference
