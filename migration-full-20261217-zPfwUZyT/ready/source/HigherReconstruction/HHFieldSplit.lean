import HigherReconstruction.HHWordArity

/-!
# Splitting a quasi-isomorphism from a minimal complex over a field

Only ordinary reflection of boundaries and lifting cycles modulo boundaries
are assumed. We first construct an ungraded splitting, then take the degree
zero and minus-one blocks. The argument uses no finite-dimensionality.
-/
namespace HigherReconstruction.HHArityCone.Word
open BarTriangular
noncomputable section
variable {k A B U W : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup W] [Module k W]

/-- H(i) injective and surjective, in coordinates for a minimal source. -/
structure Quasi (i : U →ₗ[k] W) (b : W →ₗ[k] W) : Prop where
  reflect : ∀ x y, i x = b y → x = 0
  lift : ∀ z, b z = 0 → ∃ x y, i x + b y = z

/-- A splitting of the specified inclusion i, with h vanishing on its image.
It is *constructed* from Quasi below. -/
structure Retract (i : U →ₗ[k] W) (b : W →ₗ[k] W) where
  r : W →ₗ[k] U
  h : W →ₗ[k] W
  ri : ∀ x, r (i x) = x
  rb : ∀ y, r (b y) = 0
  hi : ∀ x, h (i x) = 0
  dh : ∀ y, b (h y) + h (b y) = y - i (r y)

theorem Quasi.split {i : U →ₗ[k] W} {b : W →ₗ[k] W} (q : Quasi i b)
    (bi : ∀ x, b (i x) = 0) (bb : ∀ y, b (b y) = 0) : Nonempty (Retract i b) := by
  have surb : Function.Surjective b.rangeRestrict := by
    rintro ⟨_,y,rfl⟩
    exact ⟨y, rfl⟩
  obtain ⟨s,hs⟩ := b.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr surb)
  have se (y : LinearMap.range b) : b (s y) = y.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  let P : W →ₗ[k] W := LinearMap.id - s.comp b.rangeRestrict
  have pe (y : W) : P y = y - s (b.rangeRestrict y) := rfl
  have pc (y : W) : b (P y) = 0 := by
    rw [pe, map_sub, se]
    exact sub_self _
  have pid (y : W) (hy : b y = 0) : P y = y := by
    have hb : b.rangeRestrict y = 0 := Subtype.ext hy
    rw [pe, hb, map_zero, sub_zero]
  let J : U × W →ₗ[k] (LinearMap.ker b) :=
    (i.coprod b).codRestrict (LinearMap.ker b) fun z => LinearMap.mem_ker.mpr (by
      change b (i z.1 + b z.2) = 0
      rw [map_add, bi, bb, add_zero])
  have surJ : Function.Surjective J := by
    intro z
    obtain ⟨x,y,e⟩ := q.lift z.val (LinearMap.mem_ker.mp z.property)
    exact ⟨(x,y), Subtype.ext e⟩
  obtain ⟨T,hT⟩ := J.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surJ)
  let Pc := P.codRestrict (LinearMap.ker b) fun y => LinearMap.mem_ker.mpr (pc y)
  let r := (LinearMap.fst k U W).comp (T.comp Pc)
  have e (y : W) : i (r y) + b (T (Pc y)).2 = P y :=
    congrArg Subtype.val (LinearMap.congr_fun hT (Pc y))
  have ri (x : U) : r (i x) = x := by
    have he := e (i x)
    rw [pid _ (bi _)] at he
    apply sub_eq_zero.mp
    apply q.reflect _ (-(T (Pc (i x))).2)
    rw [map_sub, map_neg]
    rw [sub_eq_iff_eq_add]
    exact (eq_sub_of_add_eq he).trans (by rw [sub_eq_add_neg, add_comm])
  have rb (y : W) : r (b y) = 0 := by
    have he := e (b y)
    rw [pid _ (bb _)] at he
    apply q.reflect _ (y - (T (Pc (b y))).2)
    rw [map_sub]
    exact eq_sub_of_add_eq he
  let U₀ := (P - i.comp r).codRestrict (LinearMap.range b) fun y =>
    ⟨(T (Pc y)).2, by
      change b (T (Pc y)).2 = P y - i (r y)
      exact eq_sub_of_add_eq' (e y)⟩
  have ue (y : W) : (U₀ y).val = P y - i (r y) := rfl
  refine ⟨⟨r, s.comp U₀, ri, rb, ?_, ?_⟩⟩
  · intro x
    have zu : U₀ (i x) = 0 := Subtype.ext (by
      rw [ue, ri, pid _ (bi _), sub_self]; rfl)
    rw [LinearMap.comp_apply, zu, map_zero]
  · intro y
    have ub : U₀ (b y) = b.rangeRestrict y := Subtype.ext (by
      rw [ue, rb, pid _ (bb _), map_zero, sub_zero]; rfl)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, se, ue, ub, pe]
    abel

/-- A map of suspended homogeneous bases, of shift a. -/
def Degree (g : A → ℤ) (h : B → ℤ) (a : ℤ) (t : Letters k A →ₗ[k] Letters k B) : Prop :=
  ∀ x y, y ∈ (t (Finsupp.single x 1)).support → h y = g x + a

def weight (k : Type*) [Field k] (g : A → ℤ) (q : ℤ) :
    Letters k A →ₗ[k] Letters k A where
  toFun x := x.filter fun a => g a = q
  map_add' x y := by
    ext a
    simp only [Finsupp.filter_apply, Finsupp.add_apply]
    split <;> simp
  map_smul' c x := by
    ext a
    simp only [Finsupp.filter_apply, Finsupp.smul_apply, RingHom.id_apply]
    split <;> simp

theorem weight_val (g : A → ℤ) (q : ℤ) (x : Letters k A) (a : A) :
    weight k g q x a = if g a = q then x a else 0 := Finsupp.filter_apply _ x a

theorem weight_single (g : A → ℤ) (q : ℤ) (x : A) :
    weight k g q (Finsupp.single x 1) =
      if g x = q then Finsupp.single x 1 else 0 := by
  split
  · exact Finsupp.filter_single_of_pos _ ‹_›
  · exact Finsupp.filter_single_of_neg _ ‹_›

theorem weight_pure {g : A → ℤ} {q : ℤ} {x : Letters k A}
    (hx : ∀ a ∈ x.support, g a = q) (p : ℤ) :
    weight k g p x = if q = p then x else 0 := by
  ext a
  rw [weight_val]
  by_cases ha : a ∈ x.support
  · rw [hx _ ha]
    split <;> rfl
  · have x0 : x a = 0 := not_not.mp (fun h => ha (Finsupp.mem_support_iff.mpr h))
    split <;> split <;> simp [x0]

theorem letter_ext {f g : Letters k A →ₗ[k] W}
    (h : ∀ a, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro a r
  rw [show Finsupp.single a r = r • Finsupp.single a 1 by rw [Finsupp.smul_single', mul_one],
    map_smul, map_smul, h]

theorem Degree.weight {g : A → ℤ} {h : B → ℤ} {a : ℤ}
    {t : Letters k A →ₗ[k] Letters k B} (ht : Degree g h a t) (q : ℤ) (x : Letters k A) :
    t (Word.weight k g q x) = Word.weight k h (q+a) (t x) := by
  have e : t.comp (Word.weight k g q) = (Word.weight k h (q+a)).comp t := by
    apply letter_ext
    intro y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, weight_single, weight_pure (ht y)]
    simp only [add_left_inj]
    split <;> simp
  exact LinearMap.congr_fun e x

/-- Extract the block of degree a from an unrestricted linear map. -/
def block (g : A → ℤ) (h : B → ℤ) (a : ℤ) (t : Letters k A →ₗ[k] Letters k B) :
    Letters k A →ₗ[k] Letters k B :=
  Finsupp.linearCombination k fun x => weight k h (g x+a) (t (Finsupp.single x 1))

theorem block_single (g : A → ℤ) (h : B → ℤ) (a : ℤ)
    (t : Letters k A →ₗ[k] Letters k B) (x : A) :
    block g h a t (Finsupp.single x 1) = weight k h (g x+a) (t (Finsupp.single x 1)) := by
  rw [block, Finsupp.linearCombination_single, one_smul]

theorem block_degree (g : A → ℤ) (h : B → ℤ) (a : ℤ)
    (t : Letters k A →ₗ[k] Letters k B) : Degree g h a (block g h a t) := by
  intro x y hy
  rw [block_single, Finsupp.mem_support_iff, weight_val] at hy
  by_contra ne
  exact hy (if_neg ne)

theorem block_pure (g : A → ℤ) (h : B → ℤ) (a : ℤ)
    (t : Letters k A →ₗ[k] Letters k B) {x : Letters k A} {q : ℤ}
    (hx : ∀ i ∈ x.support, g i = q) : block g h a t x = weight k h (q+a) (t x) := by
  have e : x = x.sum fun i r => r • Finsupp.single i 1 := by
    simp only [Finsupp.smul_single', mul_one, Finsupp.sum_single]
  rw [e, map_finsuppSum, map_finsuppSum, map_finsuppSum]
  apply Finsupp.sum_congr
  intro i hi
  rw [map_smul, block_single, hx i hi, map_smul, map_smul]

/-- Homogeneous strong deformation retract; the condition h i = 0 will
enforce strict normalization on every tensor word with a unit. -/
structure GradedRetract (g : A → ℤ) (gB : B → ℤ) (i : Letters k A →ₗ[k] Letters k B)
    (b : Letters k B →ₗ[k] Letters k B) extends Retract i b where
  rGrade : Degree gB g 0 r
  hGrade : Degree gB gB (-1) h

variable {g : A → ℤ} {gB : B → ℤ} {i : Letters k A →ₗ[k] Letters k B}
  {b : Letters k B →ₗ[k] Letters k B}

def Retract.graded (T : Retract i b) (gi : Degree g gB 0 i)
    (gb : Degree gB gB 1 b) : GradedRetract g gB i b where
  r := block gB g 0 T.r
  h := block gB gB (-1) T.h
  ri := by
    have e : (block gB g 0 T.r).comp i = LinearMap.id := by
      apply letter_ext
      intro a
      rw [LinearMap.comp_apply, block_pure _ _ _ _ (gi a), T.ri, add_zero, add_zero,
          weight_single, if_pos rfl, LinearMap.id_apply]
    exact fun x => LinearMap.congr_fun e x
  rb := by
    have e : (block gB g 0 T.r).comp b = 0 := by
      apply letter_ext
      intro a
      rw [LinearMap.comp_apply, block_pure _ _ _ _ (gb a), T.rb, map_zero]
      rfl
    exact fun x => LinearMap.congr_fun e x
  hi := by
    have e : (block gB gB (-1) T.h).comp i = 0 := by
      apply letter_ext
      intro a
      rw [LinearMap.comp_apply, block_pure _ _ _ _ (gi a), T.hi, map_zero]
      rfl
    exact fun x => LinearMap.congr_fun e x
  dh := by
    have e : b.comp (block gB gB (-1) T.h) + (block gB gB (-1) T.h).comp b =
        LinearMap.id - i.comp (block gB g 0 T.r) := by
      apply letter_ext
      intro a
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply]
      rw [block_single, gb.weight, block_pure _ _ _ _ (gb a), block_single, gi.weight,
        show gB a + -1 + 1 = gB a by omega, show gB a + 1 + -1 = gB a by omega,
        add_zero, add_zero, ← map_add, T.dh, map_sub, weight_single, if_pos rfl]
    exact fun x => LinearMap.congr_fun e x
  rGrade := block_degree _ _ _ _
  hGrade := block_degree _ _ _ _

theorem Quasi.graded_split (q : Quasi i b)
    (bi : ∀ x, b (i x) = 0) (bb : ∀ y, b (b y) = 0)
    (gi : Degree g gB 0 i) (gb : Degree gB gB 1 b) :
    Nonempty (GradedRetract g gB i b) := by
  obtain ⟨T⟩ := q.split bi bb
  exact ⟨T.graded gi gb⟩

theorem Degree.pure {a : ℤ} (gi : Degree g gB a i) {x : Letters k A} {q : ℤ}
    (hx : ∀ a ∈ x.support, g a = q) : ∀ y ∈ (i x).support, gB y = q+a := by
  intro y hy
  have e := gi.weight q x
  rw [weight_pure hx, if_pos rfl] at e
  have ee := congrArg (fun z : Letters k B => z y) e
  change i x y = Word.weight k gB (q+a) (i x) y at ee
  rw [weight_val] at ee
  by_contra h
  exact (Finsupp.mem_support_iff.mp hy) (ee.trans (if_neg h))

theorem GradedRetract.jGrade (T : GradedRetract g gB i b) (gi : Degree g gB 0 i) :
    Degree gB gB 0 (i.comp T.r) := by
  intro x y hy
  have e := gi.pure (T.rGrade x) y hy
  simpa only [add_zero] using e

end
end HigherReconstruction.HHArityCone.Word
