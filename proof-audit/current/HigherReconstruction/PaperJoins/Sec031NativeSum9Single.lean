import HigherReconstruction.PaperJoins.Sec031FinTwoMultiplicity

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open scoped Classical BigOperators
namespace Unsuspend
namespace FinTwoMultiplicity31

open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
open HigherReconstruction.BarCoderivation MvPolynomial
open PolyComparison


private def toGround (p : Fin 2 × Fin 2) : Arc 1 2 := (p.1,Sum.inr p.2)

private theorem toGround_inj : Function.Injective toGround := by
  intro p q h
  apply Prod.ext
  · exact congrArg (fun a : Arc 1 2 => a.1) h
  · exact Sum.inr.inj (congrArg (fun a : Arc 1 2 => a.2) h)

private def groundArcs : Finset (Arc 1 2) := Finset.univ.image toGround

private theorem mem_groundArcs (a : Arc 1 2) :
    a ∈ groundArcs ↔ ∃ j : Fin 2, a.2 = Sum.inr j := by
  constructor
  · intro h
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
    exact ⟨p.2,(congrArg Prod.snd hp).symm⟩
  · rintro ⟨j,hj⟩
    exact Finset.mem_image.mpr ⟨(a.1,j),Finset.mem_univ _,Prod.ext rfl hj.symm⟩

/-- The actual native Top, not an independently ordered Graph. The slot
numbering is supplied solely by the existing number : Slot ≃ ↥arcSet. -/
def pureTop : Top 1 2 := ⟨groundArcs, by
  constructor
  · unfold groundArcs
    rw [Finset.card_image_of_injective _ toGround_inj]
    decide
  · intro a ha
    obtain ⟨j,hj⟩ := (mem_groundArcs a).mp ha
    rw [hj]
    simp⟩

private def tag (e : Slot 1 2) : Fin 2 :=
  Sum.elim (fun _ => 0) id ((frame pureTop).dst e)

private theorem tag_spec (e : Slot 1 2) : (frame pureTop).dst e = Sum.inr (tag e) := by
  obtain ⟨j,hj⟩ := (mem_groundArcs (number pureTop e).val).mp (number pureTop e).property
  change (frame pureTop).dst e = Sum.inr j at hj
  simp [tag,hj]

/-- Inverse labelling by actual ordered endpoints, intentionally NOT a
claim that particular literal Slot constructors already have that order. -/
private def actualSlot (i j : Fin 2) : Slot 1 2 :=
  (number pureTop).symm ⟨(i,Sum.inr j),(mem_groundArcs _).mpr ⟨j,rfl⟩⟩

private theorem actualSlot_src (i j : Fin 2) : (frame pureTop).src (actualSlot i j) = i := by
  simp [frame, actualSlot]

private theorem actualSlot_dst (i j : Fin 2) : (frame pureTop).dst (actualSlot i j) = Sum.inr j := by
  simp [frame, actualSlot]

private def outgoingGround (i : Fin 2) : Fin 2 ≃ ↥(outgoing (frame pureTop) i) where
  toFun j := ⟨actualSlot i j,by simp [outgoing,actualSlot_src]⟩
  invFun e := tag e.val
  left_inv j := by simp [tag, actualSlot_dst]
  right_inv e := by
    apply Subtype.ext
    apply (number pureTop).injective
    apply Subtype.ext
    apply Prod.ext
    · change (frame pureTop).src (actualSlot i (tag e.val)) = (frame pureTop).src e.val
      rw [actualSlot_src]
      have he : e.val ∈ (Finset.univ : Finset (Slot 1 2)).filter
          (fun u => (frame pureTop).src u = i) := e.property
      exact (Finset.mem_filter.mp he).2.symm
    · change (frame pureTop).dst (actualSlot i (tag e.val)) = (frame pureTop).dst e.val
      rw [actualSlot_dst]
      exact (tag_spec e.val).symm

private theorem two_outgoing (i : Fin 2) : (outgoing (frame pureTop) i).card = 2 := by
  calc
    _ = Fintype.card ↥(outgoing (frame pureTop) i) := (Fintype.card_coe _).symm
    _ = Fintype.card (Fin 2) := Fintype.card_congr (outgoingGround i).symm
    _ = 2 := Fintype.card_fin 2

private def sourceColour (s : Top 1 2) : Colour 1 2 (Fin 2) :=
  fun e => some ((frame s).src e)

private theorem binds_pure : binds (frame pureTop) (sourceColour pureTop) squares := by
  intro i
  constructor
  · intro x
    by_cases h : x = i
    · subst x
      have hf : fibre (frame pureTop) (sourceColour pureTop) i (some i) =
          outgoing (frame pureTop) i := by
        unfold fibre
        apply Finset.filter_eq_self.2
        intro e he
        change some ((frame pureTop).src e) = some i
        exact congrArg some (by simpa [outgoing] using he)
      rw [hf,two_outgoing,squares_count,if_pos rfl]
    · have hf : fibre (frame pureTop) (sourceColour pureTop) i (some x) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hsi,hcx⟩ := Finset.mem_filter.mp he
        have hsrc : (frame pureTop).src e = i := by simpa [outgoing] using hsi
        change some ((frame pureTop).src e) = some x at hcx
        exact h ((Option.some.inj hcx).symm.trans hsrc)
      rw [hf,Finset.card_empty,squares_count,if_neg h]
  · simp [fibre,sourceColour,squares,Weight.eta]

/-- A genuine inhabitant of the native Index consumed by sum9. -/
def actualIndex : Index squares 2 := ⟨(pureTop,sourceColour pureTop),binds_pure⟩

theorem actualIndex_choices : Fintype.card
    (Choices (frame actualIndex.val.1) actualIndex.val.2) = 4 :=
  squares_choices actualIndex

/-- Native original bind condition forces every repeated-square color
(including on diagrams later killed by an aerial derivative). -/
theorem only_square_colour (q : Index squares 2) (e : Slot 1 2) :
    q.val.2 e = some ((frame q.val.1).src e) := by
  let i := (frame q.val.1).src e
  change q.val.2 e = some i
  cases hc : q.val.2 e with
  | none =>
    have hm : e ∈ fibre (frame q.val.1) q.val.2 i none := by
      simp [fibre,outgoing,i,hc]
    have hz := (q.property i).2
    have he : Weight.eta ((squares i).1) = 0 := by simp [squares,Weight.eta]
    rw [he] at hz
    have h0 : (fibre (frame q.val.1) q.val.2 i none).card = 0 := by exact_mod_cast hz
    exact False.elim (((Finset.card_pos.mpr ⟨e,hm⟩).ne') h0)
  | some x =>
    by_cases h : x = i
    · rw [h]
    · have hm : e ∈ fibre (frame q.val.1) q.val.2 i (some x) := by
        simp [fibre,outgoing,i,hc]
      have hz := (q.property i).1 x
      rw [squares_count,if_neg h] at hz
      exact False.elim (((Finset.card_pos.mpr ⟨e,hm⟩).ne') hz)

theorem only_ground_top (s : Top 1 2)
    (hg : ∀ e, ∃ j : Fin 2, (frame s).dst e = Sum.inr j) : s = pureTop := by
  apply Subtype.ext
  have sub : s.val ⊆ pureTop.val := by
    intro a ha
    obtain ⟨e,he⟩ := (number s).surjective ⟨a,ha⟩
    have eqv : (number s e).val = a := congrArg Subtype.val he
    have hd : (frame s).dst e = a.2 := congrArg Prod.snd eqv
    obtain ⟨j,hj⟩ := hg e
    exact (mem_groundArcs a).mpr ⟨j,hd.symm.trans hj⟩
  exact Finset.eq_of_subset_of_card_le sub (le_of_eq (pureTop.property.1.trans s.property.1.symm))

/-- Exactly one original all-ground, properly coloured term of sum9 for the
repeated-square profile, independent of Fintype.equivOfCardEq's order. -/
theorem only_ground_index (q : Index squares 2)
    (hg : ∀ e, ∃ j : Fin 2, (frame q.val.1).dst e = Sum.inr j) : q = actualIndex := by
  have htop := only_ground_top q.val.1 hg
  apply Subtype.ext
  apply Prod.ext
  · exact htop
  · funext e
    change q.val.2 e = some ((frame pureTop).src e)
    rw [only_square_colour q e,htop]

#print axioms actualIndex
#print axioms actualIndex_choices
#print axioms only_ground_index


/-
Append inside FinTwoMultiplicity31 of hr31_fintwo_true_index_20261222.lean.
Only a direct algebraic finite-sum and unit-derivative statement: no choice
of edge orientation, no numerical graph integral and no analytic model.
-/
section OriginalSum9

variable {K k I : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] {P : Palette k I} {b m : ℕ}

/-- The existing hit_wedge proof at HHAngularGraphGround:247–254 does not use
that the hit vertex is grounded. Use the same incidence witness on any vertex. -/
private theorem wedge_hit_actual_unit (D : Decorated P b m) (t : Vertex b m)
    (e : Slot b m) (he : D.dst e = t) (x : Inputs (Vertex b m) k I) (hx : x t = 1) :
    Laurent.wedge P D.flags D.order x = 0 := by
  have hit : HigherReconstruction.ContactFormal.HKR.CF.Laurent.incoming P 1 (D.flags t) = 0 := by
    apply incoming_unit P D.label
    exact List.ne_nil_of_mem ((D.incidence t e).mpr he)
  apply List.prod_eq_zero
  have ht : t ∈ D.order := List.mem_toFinset.mp (by
    rw [D.complete]
    exact Finset.mem_univ _)
  exact List.mem_map.mpr ⟨t,ht,by rw [hx,hit]⟩

/-- Use the TRUE decorated producer only for incidence and vertex order.
The scalar being killed is Unsuspend.term9's own weight, Choices, eulerMove
and tensorExponent, and is never replaced by a free Decorated.prefactor. -/
theorem term9_zero_at_sample_unit (o : Weight.Labels I) (j : Fin (b+1) → Weight.Key I)
    (w : Fin m → E P) (v : Measure K k b m) (s : Top b m) (c : Colour b m I)
    (t : Vertex b m) (e : Slot b m) (he : (frame s).dst e = t)
    (hu : sample o j w t = 1) : term9 o P j w v s c = 0 := by
  let D : Decorated P b m := decorate P o (frame s) c (profile j)
  have hz := wedge_hit_actual_unit D t e (show D.dst e = t from he) (sample o j w) hu
  change Laurent.wedge P
    (fun z => (arrival (frame s) z).map (fun a => (flag (c a)).hit k))
    (vertices b m) (sample o j w) = 0 at hz
  unfold term9
  dsimp only
  rw [hz,smul_zero]

/-- Actual sum9 for any representative of the repeated-square pure profile,
with the two original source coefficients the literal unit. All non-ground
terms are killed by a genuine derivative of that 1; the sole all-ground
term is the actualIndex already constructed, not a substituted graph. -/
theorem original_sum9_single {P : Palette k (Fin 2)} (o : Weight.Labels (Fin 2))
    (j : Fin 2 → Weight.Key (Fin 2)) (w : Fin 2 → E P) (v : Measure K k 1 2)
    (hj : profile j = squares) (hu : ∀ i, sample o j w (Sum.inl i) = 1) :
    sum9 o P j w v = term9 o P j w v actualIndex.val.1 actualIndex.val.2 := by
  unfold sum9
  rw [hj]
  apply Finset.sum_eq_single actualIndex
  · intro q _ hq
    by_contra hn
    apply hq
    apply only_ground_index
    intro e
    cases h : (frame q.val.1).dst e with
    | inr u => exact ⟨u,rfl⟩
    | inl i =>
      exact False.elim (hn (term9_zero_at_sample_unit o j w v q.val.1 q.val.2
        (Sum.inl i) e h (hu i)))
  · intro h
    exact (h (Finset.mem_univ actualIndex)).elim

#print axioms term9_zero_at_sample_unit
#print axioms original_sum9_single
end OriginalSum9


/-
Append after original_sum9_single inside FinTwoMultiplicity31.
Source: HHAngularGraphMixed:41,54,65; HHAngularCFColours:45.
This variant quantifies actual source keys only to specify their native fields.
-/
section OriginalSquareSource
variable {k K I : Type} [Field k] [Field K] [LinearOrder K] [CharZero k]
  [Fintype I] [DecidableEq I]

omit [CharZero k] [Fintype I] in
/-- Only the COEFFICIENT of a pure x-monomial at an aerial vertex is 1.
The x exponents themselves remain in the original Weight.Key, profile, and
true Choices. No ground sample, potential, or integral is set to 1. -/
theorem emptyAerialCoefficient (o : Weight.Labels I) (a : Weight.Key I)
    (hs : a.s = ∅) (hr : a.r = 0) :
    aerialInput o k a = 1 := by
  have el : letters o a = [] := by simp [letters,hs]
  have et : Weight.eta a.s = 0 := by simp [Weight.eta,hs]
  have hp : period k (0 : ℤ) = 1 := rfl
  have hw : Unary.wedge k ([] : List I) = 1 := rfl
  rw [aerialInput,el,et,hr,zero_add,hp,hw,one_smul]

theorem original_sum9_square_fields {P : Palette k (Fin 2)} (o : Weight.Labels (Fin 2))
    (j : Fin 2 → Weight.Key (Fin 2)) (w : Fin 2 → E P) (v : Measure K k 1 2)
    (hs : ∀ i, (j i).s = ∅) (hr : ∀ i, (j i).r = 0)
    (he : ∀ i, (j i).e = Finsupp.single i 2) :
    sum9 o P j w v = term9 o P j w v actualIndex.val.1 actualIndex.val.2 := by
  apply original_sum9_single
  · funext i
    change ((j i).s,(j i).e) = (∅,Finsupp.single i 2)
    exact Prod.ext (hs i) (he i)
  · intro i
    change aerialInput o k (j i) = 1
    exact emptyAerialCoefficient o (j i) (hs i) (hr i)

#print axioms emptyAerialCoefficient
#print axioms original_sum9_square_fields
end OriginalSquareSource


/-
Append after the source-unit and original_sum9_square_fields section inside
FinTwoMultiplicity31. Key owner: OddRoofPolyFrame.lean:16; native .s, .e, .r.
-/
def squareKeys (i : Fin 2) : Weight.Key (Fin 2) where
  s := ∅
  e := Finsupp.single i 2
  r := 0

theorem squareKeys_profile : profile squareKeys = squares := rfl

/-- Full, literal, original Unsuspend.sum9 on the two square source keys.
No supplied profile, unit equation, sign, chart value or graph condition.
The surviving ORIGINAL term remains on its number(s), not lex-oriented. -/
theorem original_sum9_on_squares {k K : Type} [Field k] [CharZero k] [Field K] [LinearOrder K]
    {P : Palette k (Fin 2)} (o : Weight.Labels (Fin 2)) (w : Fin 2 → E P)
    (v : Measure K k 1 2) :
    sum9 o P squareKeys w v =
      term9 o P squareKeys w v actualIndex.val.1 actualIndex.val.2 := by
  exact original_sum9_square_fields o squareKeys w v
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

#print axioms original_sum9_on_squares

end FinTwoMultiplicity31
end Unsuspend
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
end
