import HigherReconstruction.DiagonalSelectedTwSource
import HigherReconstruction.BarNormalizedDefect
import HigherReconstruction.DiagonalSelectedStrictSources
import HigherReconstruction.HHBCCommonObjectwise
import HigherReconstruction.BarDesuspension
import HigherReconstruction.DiagonalSelectedTwExtraction
import HigherReconstruction.DiagonalSelectedUnitPacket
import HigherReconstruction.LCOriginal
import HigherReconstruction.DiagonalSelectedTwWhole
import HigherReconstruction.LQProof
import HigherReconstruction.LTAnchor
import HigherReconstruction.HHBCAnchor
import HigherReconstruction.PeifferCountConvolution
import HigherReconstruction.PeifferCountChain

/-! Recover strict source units from the actual selected arrows,
rather than adding another unitality hypothesis to the two chosen
Koszul contractions. The normalized defect theorem is applied to a
comparison with the same Taylor rows and surgically repaired unit slots.
It does not require the repaired operations to square to zero. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.StrictReflection
open BarTriangular BarVariation BarCoderivation BarNormalizedDefect BarDesuspension
open HHBarMap BarBianchi BarMarked
open scoped Classical
variable {k A B O : Type} [Field k] {H : Incidence A O} {t : O}
    {g : A → ℤ} {u : B} {v : O → A} {d : B → ℤ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 5500

def repair (d : B → ℤ) (u : B) (m : Ops k B) (w : List B) : Letters k B :=
  if u ∈ w then
    match w with
    | [x,y] => if x = u then -Finsupp.single y 1 else koszulSign k (d x) • Finsupp.single x 1
    | _ => 0
  else m w

theorem repaired {m : Ops k B} (mi : Minimal d m) (du : d u = -1) :
    UnitOps d u (repair d u m) where
  degree_unit := du
  unary_zero x := by simp [repair,mi.unary]
  unit_left x := by simp [repair]
  unit_right x := by
    by_cases e : x = u
    · subst x
      simp [repair,du,sign_neg_one]
    · simp [repair,e]
  higher_zero w hw h := by
    rw [repair,if_pos hw]
    match w with
    | [] | [_] | [_,_] => simp at h
    | _::_::_::_ => simp

theorem whole_site (d : B → ℤ) (m m' : Ops k B) (w : List B)
    (nw : w ≠ []) (small : ∀ z : List B, z.length < w.length → m z = m' z) :
    insertionBar d m (word w) - insertionBar d m' (word w) = letter (m w - m' w) := by
  rw [insertionBar_word,insertionBar_word,
    ← List.sum_toFinset _ (insertionSites_nodup w),
    ← List.sum_toFinset _ (insertionSites_nodup w),← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem ([],w,[]) (List.mem_toFinset.mpr (mem_insertionSites.mpr ⟨by simp,nw⟩))]
  · simp [insertAt,degree,word_nil,sign_zero]
  · rintro ⟨l,z,r⟩ mem ne
    obtain ⟨e,_⟩ := mem_insertionSites.mp (List.mem_toFinset.mp mem)
    have lt : z.length < w.length := by
      rw [← e,List.length_append,List.length_append]
      by_contra! h
      have el : l = [] := List.length_eq_zero_iff.mp (by omega)
      have er : r = [] := List.length_eq_zero_iff.mp (by omega)
      subst l; subst r
      apply ne
      simpa using e
    simp only [insertAt,small z lt,sub_self]


variable (P : AnchoredArrow k A B H t) (vp : P.Valid g d)

include vp in
theorem injective : Function.Injective (unary P.arrow) := by
  have E (x : Letters k B) : lin (fun i => P.source [i]) x = 0 := by
    rw [show (fun i => P.source [i]) = 0 from funext vp.minimal.unary]
    rw [show lin (0 : LRows k B B) = 0 by ext i; simp [lin],LinearMap.zero_apply]
  have h : Function.LeftInverse (lin P.inverse.back) (unary P.arrow) := by
    intro x
    have e := LinearInverse.back_source_all vp.inverse x
    rw [E,E,map_zero,zero_add] at e
    exact sub_eq_zero.mp e
  exact h.injective

variable (mixed : Objectwise H g v P.base) (s : Strict u (mixed.corner_unit t) P.arrow)

include vp mixed s in
theorem degree_mark : d u = -1 := by
  have h := vp.arrow_grade [u] (mixed.corner_unit t) (by rw [s.unit]; simp)
  rw [mixed.corner_unit_degree t] at h
  simpa [degree] using h.symm

include vp mixed s in
theorem compare :
    P.source = repair d u P.source := by
  have hu := repaired vp.minimal (degree_mark P vp mixed s)
  obtain ⟨l,r,z⟩ := mixed.corner_identity_laws t
  have ht : UnitOps (g ∘ Subtype.val) (mixed.corner_unit t) P.target :=
    ⟨mixed.corner_unit_degree t,(mixed.two_corners t t).1.unary,l,r,fun w hw le => z w hw (by omega)⟩
  funext w
  induction w using (measure (List.length (α:=B))).wf.induction with
  | h w ih =>
    by_cases hw : u ∈ w
    · have nw : w ≠ [] := by intro e; subst w; simp at hw
      have err := defect_unit_zero _ _ _ _ _ _ hu ht P.arrow s.unit s.higher
        (fun w _ => vp.arrow_grade w) w hw
      rw [defect,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,← vp.chain w,
        ← map_sub,whole_site d _ _ w nw (fun z h => ih z h)] at err
      have read (x : Letters k B) : corestrict (expand P.arrow (letter x)) = unary P.arrow x := by
        rw [← LinearMap.comp_apply (expand P.arrow) letter,HHBarMap.Model.expand_letter,
          LinearMap.comp_apply]
        exact LinearMap.congr_fun HHBarMap.Model.corestrict_letter_id _
      have diff := (read (P.source w - repair d u P.source w)).symm.trans err
      rw [map_sub,sub_eq_zero] at diff
      exact injective P vp diff
    · unfold repair; rw [if_neg hw]

include vp mixed s in
theorem source :
    StrictMinimal d u P.source := by
  have e := compare P vp mixed s
  have t := degree_mark P vp mixed s
  have hu := repaired vp.minimal t
  refine strictMinimal_intro _ _ _ vp.minimal t (fun x => ?_) (fun x => ?_) ?_
  · rw [e,hu.unit_left]; simp
  · rw [e,hu.unit_right,Finsupp.smul_single,smul_eq_mul,mul_one]
  · intro w hw hn
    rw [e,repair,if_pos hw]
    match w with
    | [] | [_] | _::_::_::_ => simp
    | [_,_] => exact False.elim (hn rfl)

#print axioms whole_site
#print axioms injective
#print axioms compare
#print axioms source
end HigherReconstruction.ContactDescent.Small.SelectedCells.StrictReflection
end


/-! A single countable packet at the given regular pair. Both models,
both Koszul sections, the two selected end comparisons, the mixed
generation witness, and all shift marks go through one and the same
embedding. We retain the inclusion equalities, not just isomorphism of
the descended tables. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
open FormalDiagonalHessian PointRecovery PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor BarTriangular BarVariation BarCoderivation HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open scoped Classical
set_option maxRecDepth 7000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 185000
variable {k K : Type} [Field k] [Field K] {I I' : Type}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
    [Algebra k R₀] [Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
    {S : Singularity k R₀} {S' : Singularity k R₁}
    {b : I → FormalDiagonalHessian.P k I} {b' : I' → FormalDiagonalHessian.P k I'}
    {r : Route S'.supported S.supported} {T : S.supported.Obj}
    (h : AtRegular (S:=S) (S':=S') r b b' T)
variable {J J' : ℤ → Type} [∀ n, Fintype (J n)] [∀ n, Fintype (J' n)]
  (A : SplitRecord b J) (B : SplitRecord b' J')
  (M : Ops k h.rows.some.labels.Label)
  {N : ℕ} (L : Layout ShiftRows.Slot.{0} N)
  (cells : TwoGeneration k h.rows.some.labels.Label N)

variable (P₀ : AnchoredArrow k (h.rows.some).labels.Label (Sigma J) (h.rows.some.matrixIncidence) (h.rows.some.labels.originE))
  (Q₁ : ChosenGenerator k (h.rows.some).labels.Label (Sigma J') N (h.rows.some.matrixIncidence) (h.rows.some.labels.originT))

/-- Named information carried by exactly the original four displayed
arrows: the two end comparisons and the two stabilizing contractions.
The marked suffixes have coordinates on the same source slots. -/
structure Passage (F : Type) [Field F] (pre : Subfield k) where
  base : Subfield k
  small : Countable base
  contains : pre ≤ base
  ι : base →+* F
  P : AnchoredArrow base (h.rows.some).labels.Label (Sigma J) (h.rows.some.matrixIncidence) (h.rows.some.labels.originE)
  Q : ChosenGenerator base (h.rows.some).labels.Label (Sigma J') N (h.rows.some.matrixIncidence) (h.rows.some.labels.originT)
  U : SideData base I false J
  V : SideData base I' false J'
  shifts : Fin 4 × Fin N → ShiftMark base (h.rows.some).labels.Label
  p_old : P.change base.subtype = P₀
  q_old : Q.change base.subtype = Q₁
  u_old : U.change base.subtype = A.original
  v_old : V.change base.subtype = B.original
  old_shift : ∀ a, (shifts a).change base.subtype = (h.rows.some).shiftRow (L.atSlot a.1 a.2)
  aligned : (P.change ι).base = (Q.change ι).base
  left_valid : (P.change ι).Valid (h.rows.some.labels.degree) (susp J)
  right_valid : (Q.change ι).Valid L ShiftRows.orig (h.rows.some.labels.originE) (h.rows.some.labels.degree) (susp J')
  u_valid : (U.change ι).FullValid (P.change ι).source
  v_valid : (V.change ι).FullValid (Q.change ι).source
  all_rows : Objectwise (h.rows.some.matrixIncidence) (h.rows.some.labels.degree) (h.rows.some.unitLabel) (Q.change ι).base
  left_min : StrictMinimal (susp J) (⟨0,A.u⟩ : Sigma J) (P.change ι).source
  right_min : StrictMinimal (susp J') (⟨0,B.u⟩ : Sigma J') (Q.change ι).source
  left_strict : Strict (⟨0,A.u⟩ : Sigma J) ((h.rows.some).unitCut (h.rows.some.labels.originE)) (P.change ι).arrow
  right_strict : Strict (⟨0,B.u⟩ : Sigma J') ((h.rows.some).unitCut (h.rows.some.labels.originT)) (Q.change ι).arrow
  u_strict : UnitRows (⟨0,A.u⟩ : Sigma J) (U.change ι).out
  v_strict : UnitRows (⟨0,B.u⟩ : Sigma J') (V.change ι).out
  slots : FiniteTw.Whole.SlotMarks L ShiftRows.orig (h.rows.some.matrixIncidence) (h.rows.some.labels.degree) (h.rows.some.unitLabel) (Q.change ι).base
  markedT : ActiveRows.Mark L (h.rows.some.unitLabel) (h.rows.some.labels.originT) 0 (Q.change ι).cells.t
  markedE : ActiveRows.Mark L (h.rows.some.unitLabel) (h.rows.some.labels.originE) 1 (Q.change ι).cells.e

variable (pre : Subfield k) (cpre : Countable pre) (emb : Universal k K)
    (a : h.Original A B M L cells P₀ Q₁)
    (pair : (h.rows.some).GenuinePair Q₁ L (h.rows.some.labels.originE)) (align : ∀ x, L.shift x = x.2.down)
    (bin : (h.rows.some).Binary M) (whole : Objectwise (h.rows.some.matrixIncidence) (h.rows.some.labels.degree) (h.rows.some.unitLabel) M)

include a pair align bin whole cpre emb in
theorem passage : Nonempty (h.Passage A B L P₀ Q₁ K pre) := by
  have w₀ : Objectwise (h.rows.some.matrixIncidence) (h.rows.some.labels.degree) (h.rows.some.unitLabel) P₀.base := by rwa [a.shared.1]
  have w₁ : Objectwise (h.rows.some.matrixIncidence) (h.rows.some.labels.degree) (h.rows.some.unitLabel) Q₁.base := by rwa [a.shared.2.1]
  have b₁ : (h.rows.some).Binary Q₁.base := by rwa [a.shared.2.1]
  have sl : StrictMinimal (susp J) (⟨0,A.u⟩ : Sigma J) P₀.source :=
    StrictReflection.source P₀ a.onE w₀ a.unit₀
  have sr : StrictMinimal (susp J') (⟨0,B.u⟩ : Sigma J') Q₁.source :=
    StrictReflection.source Q₁.diagonalAnchor
      (Q₁.diagonalAnchor_valid L ShiftRows.orig (h.rows.some.labels.degree) a.onT) w₁ a.unit₁
  let i : Fin 4 × Fin N → ShiftRows.Slot.{0} := fun z => L.atSlot z.1 z.2
  obtain ⟨K₀,small,le,ι,Q,P,U,V,W,eqQ,eqP,eqU,eqV,eqW,same,_,vQ,vP,vU,vV,_⟩ :=
    descend_full_stabilizations Q₁ P₀ A.original B.original L ShiftRows.orig (h.rows.some.labels.degree)
      (a.shared.1.trans a.shared.2.1.symm) w₁.minimal a.onT a.onE a.split₀.1 a.split₁.1
      (fun z => (h.rows.some).shiftRow (i z))
      (fun z => ShiftRows.negBit ((i z).2.down - 1))
      (fun z => ShiftRows.negBit (-(i z).2.down - 1))
      (fun z => by rw [align]; exact (h.rows.some).valid w₁.minimal b₁ (i z)) pre cpre emb
  obtain ⟨objs,minL,minR,stL,stR,uU,uV⟩ := all_units_after K₀.subtype ι
    P Q U V (h.rows.some.labels.degree) (h.rows.some.unitLabel) (⟨0,A.u⟩ : Sigma J) (⟨0,B.u⟩ : Sigma J') ((h.rows.some).unitCut (h.rows.some.labels.originE)) ((h.rows.some).unitCut (h.rows.some.labels.originT))
    (by rwa [eqQ]) (by rwa [eqP]) (by rwa [eqQ])
    (by rw [eqP]; exact a.unit₀) (by rw [eqQ]; exact a.unit₁)
    (by rw [eqU]; exact a.split₀.2) (by rw [eqV]; exact a.split₁.2)
  obtain ⟨slots,⟨tm⟩,⟨em⟩⟩ := (h.rows.some).source_marks Q₁ a.onT w₁.minimal b₁
    Q K₀.subtype ι eqQ align W eqW pair
  exact ⟨K₀,small,le,ι,P,Q,U,V,W,eqP,eqQ,eqU,eqV,eqW,same,vP,vQ,vU,vV,
    objs,minL,minR,stL,stR,uU,uV,slots,tm,em⟩

theorem Passage.recover (p : h.Passage A B L P₀ Q₁ K pre) :
    MvPowerSeries.map p.base.subtype p.U.f = A.f ∧
    MvPowerSeries.map p.base.subtype p.V.f = B.f ∧
    ContactDescent.Small.columns p.base.subtype p.U.b = b ∧
    ContactDescent.Small.columns p.base.subtype p.V.b = b' := by
  exact ⟨congrArg SideData.f p.u_old,congrArg SideData.f p.v_old,
    congrArg SideData.b p.u_old,congrArg SideData.b p.v_old⟩

#print axioms passage
#print axioms Passage.recover
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end


/-! Derive both ends at the actual regular pair, then transport through
one common packet, retaining the selected T. Nothing here asks for
a finite twisted lift on either side of the field change. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
open FormalDiagonalHessian PointRecovery PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor BarTriangular BarVariation BarCoderivation HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open scoped Classical
set_option maxRecDepth 7000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 185000
variable {k K : Type} [Field k] [Field K] {I I' : Type}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
    [Algebra k R₀] [Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
    {S : Singularity k R₀} {S' : Singularity k R₁}
    {b : I → FormalDiagonalHessian.P k I} {b' : I' → FormalDiagonalHessian.P k I'}
    {r : Route S'.supported S.supported} {T : S.supported.Obj}
    (h : AtRegular (S:=S) (S':=S') r b b' T)
variable {J J' : ℤ → Type} [∀ n, Fintype (J n)] [∀ n, Fintype (J' n)]
  (A : SplitRecord b J) (B : SplitRecord b' J')

open HHPrimitive.Anchor.Local
open ContactDescent.Small.SelectedCells.FiniteTw

variable (pre : Subfield k) (cpre : Countable pre) (emb : Universal k K)

structure Taken (F : Type) [Field F] where
  N : ℕ
  L : Layout ShiftRows.Slot.{0} N
  original : Ops k (h.rows.some).labels.Label
  cells : TwoGeneration k (h.rows.some).labels.Label N
  P : AnchoredArrow k (h.rows.some).labels.Label (Sigma J) (h.rows.some.matrixIncidence) (h.rows.some.labels.originE)
  Q : ChosenGenerator k (h.rows.some).labels.Label (Sigma J') N (h.rows.some.matrixIncidence) (h.rows.some.labels.originT)
  initial : h.Original A B original L cells P Q
  p : h.Passage A B L P Q F pre

include cpre emb in
theorem selected_through (D : LHInput k)
    (m : Ops k (h.rows.some).labels.Label)
    (F : ShiftRows.Native.Projection (h.rows.some) m)
    (hm : ShiftRows.Native.Shape (h.rows.some) m) :
    Nonempty (h.Taken A B pre K) := by
  obtain ⟨N,L,c,align,⟨x⟩,⟨y⟩⟩ :=
    ShiftRows.Native.from_selected (h.rows.some) h.image.byE h.image.byT
  obtain ⟨init,pair,bin,whole,_⟩ := h.selected_raw A B m D F hm L x y c
  obtain ⟨p⟩ := h.passage A B m L (h.rawCells m F hm L x y) _ _
    pre cpre emb init pair align bin whole
  exact ⟨N,L,m,h.rawCells m F hm L x y,_,_,init,p⟩

namespace Taken
variable {h A B pre} (d : h.Taken A B pre K)

theorem target_hulls
    {C M : Category.{0,0,1} K} {objects : ShiftRows.Slot.{0} → C.Obj}
    {grid : Grid C objects} (u : Composable.UnitData grid d.p.all_rows)
    (Y : C.dg.Embedding M.dg) (hc : M.dg.Pretriangulated) :
    M.dg.Hull (Y.obj (objects (h.rows.some.labels.originE))) (Y.obj (objects (h.rows.some.labels.originT))) ∧
    M.dg.Hull (Y.obj (objects (h.rows.some.labels.originT))) (Y.obj (objects (h.rows.some.labels.originE))) := by
  have v := d.p.right_valid
  exact u.whole.actual_hulls Y d.L ShiftRows.orig (h.rows.some.labels.originE) (h.rows.some.labels.originT) _ hc v.chosen
    v.incidence v.thick d.p.slots d.p.markedT d.p.markedE

#print axioms target_hulls
end Taken
#print axioms selected_through
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end


/-! The remaining one-object external theorem is the ordinary COS
strictly unital envelope (Remark 3.3/Proposition 3.5, applied to the
chosen minimal source). We need only its adjunction on the singleton
coefficients, for an arbitrary dg target; no comparison on either
chosen arm, no target quasi-isomorphism and no naturality square is
built in. Conditions on the input to this theorem include the *full*
plus-d signed twisting identity in homogeneous coordinates. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open DiagonalTower DiagonalDGA DiagonalClasses PointRecovery.Morita
open Characteristic.K Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap BarNormalizedDefect
open HHPrimitive.Anchor
open FiniteTw
open scoped Classical
set_option maxRecDepth 7000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 150000
variable {k A B O : Type} [Field k] {J : ℤ → Type} [∀ n, Fintype (J n)]
  {C : Category.{0,0,1} k} {objects : O → C.Obj}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)} {u : Sigma J}

/-- A homogeneous coordinate injection suffices, not a surjection
onto all letters (one end of a mixed category is the main example). -/
structure Code (Y : DiagonalDGA.Algebra k) (B : Type) where
  put : ∀ n, Y.c.X n →ₗ[k] Letters k B
  inj : ∀ n, Function.Injective (put n)
  raw : Ops k B
  diff : ∀ n x, unary raw (put n x) = put (n+1) (Y.c.d n x)
  mul : ∀ p q x y, Bridge.bil raw (put p x) (put q y) =
    koszulSign k (p-1) • put (p+q) (Y.m (show p+q=p+q from rfl) x y)
  high : ∀ w, 2 < w.length → raw w = 0

structure ToDG (Z : Code Y B) (u : Sigma J) (m : Ops k (Sigma J))
    (f : List (Sigma J) → Letters k B) : Prop where
  empty : f [] = 0
  weight : ∀ w, ∃ x, Z.put (degree (susp J) w+1) x = f w
  unit : f [u] = Z.put 0 Y.u
  high : ∀ w, u ∈ w → 2 ≤ w.length → f w = 0
  relation : ∀ w, taylor f (insertionBar (susp J) m (word w)) =
    unary Z.raw (f w) + ((splits w).map fun p =>
      Bridge.bil Z.raw (f p.1) (f p.2)).sum

omit [∀ n, Fintype (J n)] in
theorem relation {Z : Code Y B} {f : List (Sigma J) → Letters k B} {g : B → ℤ}
    (empty : f [] = 0)
    (chain : (expand f).comp (insertionBar (susp J) m) =
      (insertionBar g Z.raw).comp (expand f)) (w : List (Sigma J)) :
    taylor f (insertionBar (susp J) m (word w)) =
    unary Z.raw (f w) + ((splits w).map fun p =>
      Bridge.bil Z.raw (f p.1) (f p.2)).sum := by
  have e := congrArg corestrict (LinearMap.congr_fun chain (word w))
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← LinearMap.comp_apply corestrict (expand f),
    corestrict_expand,← LinearMap.comp_apply corestrict (insertionBar g Z.raw),
    corestrict_insertion] at e
  exact e.trans (Bridge.at_word Z.raw Z.high f empty w)

def atom (n : ℤ) (i : J n) : (zeroCode k (susp J)).X n :=
  ⟨Finsupp.single ⟨n,i⟩ 1,Finsupp.single_mem_supported k _
    (show susp J ⟨n,i⟩ = n-1 from rfl)⟩

theorem span (n : ℤ) (x : (zeroCode k (susp J)).X n) :
    ∃ a : J n → k, (∑ i, a i • atom (k:=k) n i) = x := by
  obtain ⟨a,e⟩ := Bridge.send_onto n x.val x.property
  refine ⟨a,Subtype.ext ?_⟩
  let p := (Characteristic.Unfold.Fiber k (susp J) (n-1)).subtype
  change p (∑ i, a i • atom (k:=k) n i) = _
  rw [map_sum]
  simp only [map_smul]
  exact e

/-- The external strictly-unital envelope, weakened to the portion of
the adjunction used here. The universal quantifier ranges over dg
targets and strict twisting cochains, not a pair of chosen comparisons. -/
structure Envelope (u : Sigma J) (m : Ops k (Sigma J))
    (_strict : StrictMinimal (susp J) u m) where
  Q : DiagonalDGA.Algebra k
  η : Chain (zeroCode k (susp J)) Q.c
  quasi : Quasi η
  factor : ∀ {Y : DiagonalDGA.Algebra k} {B : Type} (Z : Code Y B)
      {f : List (Sigma J) → Letters k B}, ToDG Z u m f →
      ∃ φ : Morphism (RingHom.id k) Q Y, ∀ n (i : J n),
        Z.put n (φ.f.app n (η.app n (atom (k:=k) n i))) = f [⟨n,i⟩]

/-- The square is obtained on every homogeneous cochain from the
singleton data by the finite-dimensional expansion of each graded piece. -/
private theorem byApp {E F : Cochain k} (a b : Chain E F) (e : a.app = b.app) : a = b := by
  cases a; cases b; cases e; rfl

theorem extend {s : StrictMinimal (susp J) u m} (U : Envelope u m s)
    (Z : Code Y B) {f : List (Sigma J) → Letters k B} (F : ToDG Z u m f)
    (L : Chain (zeroCode k (susp J)) Y.c)
    (read : ∀ n (x : (zeroCode k (susp J)).X n), Z.put n (L.app n x) = unary f x.val) :
    ∃ φ : Morphism (RingHom.id k) U.Q Y, φ.f.comp U.η = L := by
  obtain ⟨φ,h⟩ := U.factor Z F
  have e : (φ.f.comp U.η).app = L.app := by
    funext n
    apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := span n x
    simp only [map_sum,map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (Z.inj n ?_)
    erw [read n (atom n i)]
    exact (h n i).trans (unary_single f ⟨n,i⟩).symm
  exact ⟨φ,byApp _ _ e⟩

#print axioms relation
#print axioms span
#print axioms extend


section Koszul
open FormalDiagonalHessian DiagonalMixed
variable {I : Type} [Fintype I] [DecidableEq I] (S : SideData k I false J)
    (V : S.FullValid m) (hm : ContactDescent.Small.Minimal (susp J) m)

def koszul : Code (HExt.model S.b false) (Bridge.Basis k I) where
  put := Bridge.encode S.b false
  inj := Bridge.encode_inj S.b false
  raw := operations S.b false
  diff n x := (Bridge.encode_d n x).symm
  mul p q x y := by
    have e : Bridge.encode S.b false (p+q) (koszulSign k (p-1) • (HExt.model S.b false).m rfl x y)
        = Bridge.bil (operations S.b false) (Bridge.encode S.b false p x) (Bridge.encode S.b false q y) :=
      mul_symm S.b false (show p+q=p+q from rfl) x y
    rwa [map_smul,eq_comm] at e
  high := no_higher S.b false

theorem read_full (n : ℤ) (x : (zeroCode k (susp J)).X n) :
    (koszul S).put n ((fullFirst S V hm).app n x) = unary (Bridge.terms V.morphism) x.val := by
  change ((dg S.b false n).symm (dg S.b false n ((fullArrow S V hm).first n x))).val = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

include hm in
theorem left_dg (j : J 0) (e : UnitRows (⟨0,j⟩ : Sigma J) S.out) :
    ToDG (koszul S) (⟨0,j⟩ : Sigma J) m (Bridge.terms V.morphism) := by
  refine ⟨Bridge.terms_empty V.morphism,fun w => ⟨(into_onto S.b _ (V.morphism.grade w)).choose,rfl⟩,?_,?_,
    relation (Z:=koszul S) (Bridge.terms_empty V.morphism) (Bridge.intertwine V.morphism hm)⟩
  · have p := read_full S V hm 0 (unitCell (susp J) ⟨0,j⟩ rfl)
    rw [fullFirst_unit S V hm j e] at p
    exact (unary_single _ _).symm.trans p.symm
  · intro w h l
    apply Bridge.decode_inj S.b false (degree (susp J) w + 1) (Bridge.encode_mem _ _) (Submodule.zero_mem _)
    change Bridge.decode S.b false (degree (susp J) w + 1) (Bridge.terms V.morphism w) =
      Bridge.decode S.b false (degree (susp J) w + 1) 0
    rw [Bridge.terms_dec,e.2 w h l,map_zero]

#print axioms koszul
#print axioms read_full
#print axioms left_dg
end Koszul


section Ambient
variable {H : Incidence A O} {g : A → ℤ} {unit : O → A} {a : Ops k A}
    {W : Objectwise H g unit a} {U : UniversalFamily g unit a W C objects}
    {D : Grid C objects} {t : O}

def ambient (D : Grid C objects) (t : O) : Code (C.dg.atLabel (objects t)) D.Key where
  put := D.put t t
  inj n := Function.LeftInverse.injective (show Function.LeftInverse (D.read t t n)
    (D.put t t n) from D.read_put t t n)
  raw := D.raw
  diff := D.differential t t
  mul p q x y := D.product t t t p q x y
  high z h := by
    match z with
    | [] | [_] | [_,_] => simp at h
    | _::_::_::_ => rfl

variable (F : Whole D U) (P : AnchoredArrow k A (Sigma J) H t) (V : P.Valid g (susp J))
    (same : P.base = a) (st : Strict u (W.corner_unit t) P.arrow)

/-- Projection of the genuine unit map regarded as a map out of the
endomorphism corner, before taking the composite with the chosen P. -/
def diagonal (F : Whole D U) (t : O) : Words k (HomLabel H t t) →ₗ[k] Letters k D.Key :=
  (taylor F.F).comp (Corner.incl H t).toLinearMap

theorem diagonal_word (z : List (HomLabel H t t)) :
    diagonal F t (word z) = F.F (z.map Subtype.val) := by
  rw [diagonal,LinearMap.comp_apply,AlgHom.toLinearMap_apply,Corner.incl_word,taylor_word]
  cases z
  · exact F.none.symm
  · rfl

def staged := through (wholeTerms P) F.F

omit [∀ n, Fintype (J n)] in
theorem staged_read (z : List (Sigma J)) :
    staged F P z = diagonal F t (expand P.arrow (word z)) := by
  rw [staged,HHPrimitive.Anchor.through,HHPrimitive.extract,LinearMap.comp_apply,wholeTerms_expand,
    LinearMap.comp_apply,← LinearMap.comp_apply corestrict (expand F.F),corestrict_expand]
  rfl

omit [∀ n, Fintype (J n)] in
theorem staged_empty : staged F P [] = 0 := by
  rw [staged_read,expand_empty,← word_nil,diagonal_word]
  exact F.none

include V in
omit [∀ n, Fintype (J n)] in
theorem staged_degree (z : List (Sigma J)) :
    ∃ x, D.put t t (degree (susp J) z+1) x = staged F P z := by
  rw [staged_read]
  refine ⟨_,D.put_read ?_⟩
  suffices q : diagonal F t (expand P.arrow (word z)) ∈
      Finsupp.supported k k {b : D.Key | b.1 = (t,t,degree (susp J) z+1)} from
    fun _ hb => (Finsupp.mem_supported k _).mp q hb
  generalize ex : expand P.arrow (word z) = x
  rw [← Finsupp.sum_single x,map_finsuppSum]
  refine Submodule.sum_mem _ fun i hi => ?_
  change diagonal F t (MonoidAlgebra.single i (x i)) ∈ _
  rw [show (MonoidAlgebra.single i (x i) : Words k (HomLabel H t t)) =
         x i • MonoidAlgebra.single i 1 by rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]]
  rw [map_smul]
  apply Submodule.smul_mem
  rw [← ex] at hi
  let l := FreeMonoid.toList i
  have e : degree (g ∘ Subtype.val) l = degree (susp J) z :=
    (Finsupp.mem_supported k _).mp
      (expand_word_grade P.arrow (susp J) _ (fun w _ => V.arrow_grade w) z) hi
  change diagonal F t (word l) ∈ _
  rw [diagonal_word]
  have path (w : List (HomLabel H t t)) : H.Path t t (w.map Subtype.val) := by
    induction w with
    | nil => exact .nil t
    | cons b l ih => exact .cons b.property.1 b.property.2 ih
  apply (Finsupp.mem_supported k _).mpr
  intro b hb
  have ne : l.map Subtype.val ≠ [] := by
    intro hz
    rw [hz,F.none] at hb
    simp at hb
  have deg := F.grade _ ne b hb
  rw [Corner.grade_map H t g l,e] at deg
  have typed := F.typed (path l) b hb
  change b.1.2.2-1 = degree (susp J) z at deg
  exact Prod.ext typed.1 (Prod.ext typed.2 (show b.1.2.2 = degree (susp J) z+1 by omega))

include st in
omit [∀ n, Fintype (J n)] in
theorem staged_strict (z : List (Sigma J)) (h : u ∈ z) (len : 2 ≤ z.length) :
    staged F P z = 0 := by
  rw [staged_read]
  refine linear_kill _ ?_ (expand_preserves_degenerate P.arrow st.higher st.unit
    (supported_word ⟨h,len⟩))
  intro w hw
  rw [diagonal_word]
  exact F.strict _ ⟨t,List.mem_map.mpr ⟨_,hw.1,rfl⟩⟩ (by rw [List.length_map]; have := hw.2; omega)

include V same in
omit [∀ n, Fintype (J n)] in
theorem staged_chain :
    (expand (staged F P)).comp (insertionBar (susp J) P.source) =
      (insertionBar D.g D.raw).comp (expand (staged F P)) := by
  have b : Objectwise H g unit P.base := by rw [same]; exact W
  have c : CoalChain (susp J) g P.source a (wholeTerms P) := by
    rw [← same]
    exact wholeTerms_chain P g unit V b
  exact HHPrimitive.Anchor.chain (wholeTerms P) F.F _ (insertionBar g a) _
    (ext_word c) (ext_word F.chain)

include V same st in
omit [∀ n, Fintype (J n)] in
theorem right_dg : ToDG (ambient D t) u P.source (staged F P) := by
  refine ⟨staged_empty F P,staged_degree F P V,?_,staged_strict F P st,
    relation (Z:=ambient D t) (staged_empty F P) (staged_chain F P V same)⟩
  rw [staged_read,expand_singleton,st.unit,letter_single,one_smul,diagonal_word]
  exact F.id t

omit [∀ n, Fintype (J n)] in
theorem read_staged (n : ℤ) (x : (zeroCode k (susp J)).X n) :
    (ambient D t).put n (((U.r t t).comp (cornerFirst P g V)).app n x) =
      unary (staged F P) x.val := by
  rw [staged,HHPrimitive.Anchor.first,LinearMap.comp_apply,wholeTerms_read_degree P g V n x]
  exact (F.first t t n ((cornerFirst P g V).app n x)).symm

#print axioms ambient
#print axioms staged_degree
#print axioms staged_strict
#print axioms staged_chain
#print axioms right_dg
#print axioms read_staged
end Ambient


section Both
variable {I : Type} [Fintype I] [DecidableEq I]
    {H : Incidence A O} {g : A → ℤ} {unit : O → A} {a : Ops k A}
    {W : Objectwise H g unit a} {U : UniversalFamily g unit a W C objects}
    {D : Grid C objects} {t : O}

/-- The two universal comparisons on *one* chosen end. Both start
from the same envelope and its unit; rho is exactly the restriction
of the single mixed COS unit, not independent input. -/
theorem chosen (F : Whole D U) (P : AnchoredArrow k A (Sigma J) H t)
    (v : P.Valid g (susp J)) (S : SideData k I false J) (q : S.FullValid P.source)
    (same : P.base = a) (j : J 0)
    (uS : UnitRows (⟨0,j⟩ : Sigma J) S.out)
    (st : Strict (⟨0,j⟩ : Sigma J) (W.corner_unit t) P.arrow)
    (s : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) P.source)
    (E : Envelope (⟨0,j⟩ : Sigma J) P.source s) :
    Nonempty (FixedUniversalLeg P g v S q C objects (U.r t t)) := by
  obtain ⟨l,hl⟩ := extend E (koszul S) (left_dg S q v.minimal j uS)
    (fullFirst S q v.minimal) (read_full S q v.minimal)
  obtain ⟨r,hr⟩ := extend E (ambient D t) (right_dg F P v same st)
    ((U.r t t).comp (cornerFirst P g v)) (read_staged F P v)
  exact ⟨E.Q,E.η,E.quasi,l,r,hl,hr⟩

#print axioms chosen
end Both
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end

