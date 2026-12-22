import HigherReconstruction.DiagonalSelectedTwIntrinsic

/-! The printed direct (iii)→(i): a new hyperbolic pair does not
change a primitive corner. We first convert the actual finite family
of graded projections into a summand in the unmarked perfect hull.
No additive-completion or classical generator assertion is supplied. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle DiagonalClasses
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
    {N : ℕ} {T K : D}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5700

namespace FiniteSum
variable (hc : L.Pretriangulated)

include hc in
theorem finite_rows (X : Fin N → D) (hX : ∀ i, L.Hull K (X i)) (S : Finset (Fin N)) :
    ∃ V, Nonempty (Span L X (fun _ _ => 0) S V) ∧ L.Hull K V := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨V,s,_⟩ := UnitPair.zero_object hc.2 K
    exact ⟨V,⟨Span.empty L _ _ V⟩,.summand s .base⟩
  | @insert i S hi ih =>
    obtain ⟨V,⟨A⟩,hV⟩ := ih
    obtain ⟨Z,zs⟩ := hc.1 V (-1)
    obtain ⟨s⟩ := Down.available zs
    have flat : FlatRow (L:=L) (X:=X) S (fun _ _ => 0) i := by
      intro j _
      simp
    obtain ⟨W,c,eq,rep⟩ := hc.2 _ _ (A.f s flat)
    obtain ⟨d⟩ := UnitPair.obtain_pair rep
    obtain ⟨a,b,ab,_⟩ := zs
    exact ⟨W,⟨A.extend s hi (fun _ _ => rfl) flat eq rep d⟩,
      .cone ⟨c,rep⟩ (.summand (n:=-1) ⟨a,b,ab⟩ hV) (hX i)⟩

include hc in
theorem through_zero (X : Fin N → D) (hX : ∀ i, L.Hull K (X i))
    (f : ∀ i, L.Hom T (X i) 0) (g : ∀ i, L.Hom (X i) T 0)
    (back : (∑ i, L.comp (zero_add 0) (g i) (f i)) = L.ident T) : L.Hull K T := by
  obtain ⟨V,⟨A⟩,hV⟩ := finite_rows hc X hX Finset.univ
  let j (i) : L.ZMap T (X i) 0 := pick _ _ (f i)
  let p (i) : L.ZMap (X i) T 0 := pick _ _ (g i)
  have q : cls (L.hom T T) 0 (∑ i, L.zcomp (zero_add 0) (p i) (j i)) = L.ident T := by
    rw [map_sum]
    exact back
  rw [ident,cls_eq,Submodule.coe_sum] at q
  obtain ⟨b,hb⟩ := (boundary_at (D:=L.hom T T) (n:=(-1:ℤ)) _).mp q
  have z : Witness L X (fun _ _ => 0) Finset.univ T :=
    { ex := fun i => (j i).val
      ep := fun i => (p i).val
      h := b
      outX := fun i hi => (hi (Finset.mem_univ _)).elim
      outP := fun i hi => (hi (Finset.mem_univ _)).elim
      dx := by
        intro i _
        simp
      dp := by
        intro i _
        simp
      dh := hb }
  exact .summand (z.span_split A) hV

include hc in
theorem through_grade {B : Type} [Fintype B] (d : B → ℤ)
    (f : ∀ i, L.Hom T K (d i)) (g : ∀ i, L.Hom K T (-d i))
    (back : (∑ i, L.comp (neg_add_cancel (d i)) (g i) (f i)) = L.ident T) :
    L.Hull K T := by
  let e := (Fintype.equivFin B).symm
  choose X hx using fun i => hc.1 K (d (e i))
  choose a b ha hb using hx
  refine through_zero hc X (fun i => .summand (n:=d (e i)) ⟨a i,b i,ha i⟩ .base)
    (fun i => L.comp (neg_add_cancel _) (b i) (f (e i)))
    (fun i => L.comp (neg_add_cancel _) (g (e i)) (a i)) ?_
  refine Eq.trans ?_ ((Equiv.sum_comp e
    (fun i => L.comp (neg_add_cancel (d i)) (g i) (f i))).trans back)
  apply Finset.sum_congr rfl
  intro i _
  rw [L.reassocH (neg_add_cancel _) (zero_add 0) (add_zero _) (neg_add_cancel _)
      (g (e i)) (a i) _,
    ← L.reassocH (add_neg_cancel _) (zero_add _) (neg_add_cancel _) (add_zero _)
      (a i) (b i) (f (e i)),hb i,(unitH (f (e i))).1]

#print axioms finite_rows
#print axioms through_zero
#print axioms through_grade
end FiniteSum
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct
open DiagonalMixed DiagonalOrdinary DiagonalEnriched DiagonalClasses
open PointRecovery PointRecovery.Morita BRTV BRTV.Hyperbolic
open FormalDiagonalHessian MvPowerSeries
open Axis.Hyper Axis.Residual Axis.Residual.Small
open scoped Classical
variable {k I : Type} [Field k] {F : P k I}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 7900

/-- The raw graded retraction is actually used, including its differential
witness. No assumption that a single primitive is isomorphic to the point. -/
theorem raw_retract {T K : (free F).Obj}
    (h : PointRecovery.Retracts (k:=k) (I:=I) (p:=curvature F) T K) :
    (free F).dg.Hull K T := by
  obtain ⟨B,inst,d,f,g,hf,hg,H₀,hH⟩ := h
  let L := (free F).dg
  let j : ∀ i, L.ZMap T K (d i) := fun i => ⟨f i,hf i⟩
  let p : ∀ i, L.ZMap K T (-d i) := fun i => ⟨g i,hg i⟩
  refine Table.Suffix.FiniteSum.through_grade (L:=L) (T:=T) (K:=K)
    (Slice.pre _ _) d (fun i => cls (L.hom T K) _ (j i))
    (fun i => cls (L.hom K T) _ (p i)) ?_
  simp only [Table.comp_cls]
  rw [← map_sum,Table.ident,cls_eq,Submodule.coe_sum]
  have ht := boundary_at (D:=L.hom T T) (n:=-1)
  norm_num at ht
  exact (ht _).mpr ⟨H₀,hH.symm⟩

variable [Fintype I] [DecidableEq I]
    {J : Type} [Fintype J] {y w : J → I} {b : I → P k I}

def same_hull (B : Blocks ∅ b y w) (hb : Splits F b) :
    QuasiEquivalence ((free F).hull (point hb)) ((free F).hull (B.primitive hb)) :=
  exchange (C:=free F)
    (Slice.to_hull (Cones.Thick.strict _ (B.ordinarySplit hb) .start))
    (raw_retract (F:=F) (B.generated hb))

/-- Nonvanishing quadratic terms in the *old* directions are allowed.
Only the added hyperbolic coordinates are extracted. -/
theorem block (co : Coordinates y w none)
    (r : Rest (axes y w none) → P k (Rest (axes y w none))) :
    Blocks ∅ (raw y w none r) y w :=
  ⟨by simp,co.apart,co.right,co.raw_left r,co.raw_right r⟩

theorem fitted (co : Coordinates y w none)
    (r : Rest (axes y w none) → P k (Rest (axes y w none))) :
    Layout (block co r) none := by
  refine ⟨(fun _ h => by cases h),?_⟩
  intro i hi j hj
  rw [raw_rest hj,erase_inline hi]

#print axioms raw_retract
#print axioms same_hull
#print axioms block
#print axioms fitted

def lo (I : Type) (_ : Unit) : Plus I := .inr false
def hi (I : Type) (_ : Unit) : Plus I := .inr true

omit [DecidableEq I] [Fintype I] in
theorem standard (I : Type) : Coordinates (lo I) (hi I) none := by
  refine ⟨fun _ _ _ => Subsingleton.elim ..,fun _ _ _ => Subsingleton.elim ..,?_,?_,?_⟩ <;>
    simp [lo,hi]

abbrev added (I : Type) [Fintype I] [DecidableEq I] := axes (lo I) (hi I) none

def residual (I : Type) [Fintype I] [DecidableEq I] : I ≃ Rest (added I) :=
  Equiv.ofBijective (fun i => ⟨Sum.inl i,by simp [added,mem_axes,lo,hi]⟩)
    ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), by
      rintro ⟨i,hh⟩
      cases i with
      | inl l => exact ⟨l,rfl⟩
      | inr u =>
        cases u
        · exact (hh (left_ax (y:=lo I) (w:=hi I) (o:=none) ())).elim
        · exact (hh (right_ax (y:=lo I) (w:=hi I) (o:=none) ())).elim⟩

abbrev ren (F : P k I) : P k (Rest (added I)) := labelEquiv k (residual I) F

theorem inclusion (F : P k I) : inlineP k (added I) (ren F) = incl F := by
  change inlineP k _ (labelSubst k (residual I) F) = _
  rw [inlineP,labelSubst,incl,substAlgHom_apply,substAlgHom_apply,substAlgHom_apply,
    subst_comp_subst_apply (label_safe (residual I)) (safeIn k (added I))]
  have e : (fun i => MvPowerSeries.subst (variablesIn k (added I))
      (X (residual I i) : P k (Rest (added I)))) = old (I:=I) (k:=k) := by
    funext i
    rw [subst_X (safeIn k (added I))]
    rfl
  rw [e]

theorem actual_pair (F : P k I) :
    splitF (lo I) (hi I) none (ren F) = BRTV.Hyperbolic.add F := by
  rw [splitF,quadratic,add_zero,inclusion,BRTV.Hyperbolic.add,add_comm]
  simp [lo,hi,BRTV.Hyperbolic.pair]

theorem ren_nz (h : F ≠ 0) : ren F ≠ 0 := fun q =>
  h ((labelEquiv k (residual I)).injective (q.trans (map_zero _).symm))

theorem ren_sq (d : F ∈ IsLocalRing.maximalIdeal (P k I)^2) :
    ren F ∈ IsLocalRing.maximalIdeal (P k (Rest (added I)))^2 :=
  label_order (residual I) d

/-- Only relabel the old variables. No Morse procedure and no
comparison of two different hypersurfaces is used at this step. -/
theorem base_ring (F : P k I) : Nonempty (Hyp F ≃ₐ[k] Hyp (ren F)) := by
  have c : Contact F (ren F) := ⟨labelEquiv k (residual I),1,isUnit_one,(one_mul _).symm⟩
  exact c.quotient

#print axioms residual
#print axioms inclusion
#print axioms actual_pair
#print axioms ren_nz
#print axioms ren_sq
#print axioms base_ring

variable {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [IsLocalRing R] [IsLocalRing S] {Z : Singularity k R} {W : Singularity k S}

/-- The single H⁰ identification needed to restrict a BRTV arrow
is supplied by PV on that exact presentation. -/
theorem residue (src : BRTVon Z) (h : F ≠ 0) (d : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (e : R ≃ₐ[k] Hyp F) (hb : Splits F b) :
    Nonempty (Route ((free F).hull (point hb)) Z.supported) := by
  obtain ⟨a⟩ := src _ h d e
  exact (a.through h d).on_hull (a.marks h d hb)

theorem coincide (src : BRTVon Z) (tgt : BRTVon W) (h : F ≠ 0)
    (d : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (e : R ≃ₐ[k] Hyp F) (t : S ≃ₐ[k] Hyp F) :
    Nonempty (Route Z.supported W.supported) := by
  obtain ⟨b,hb⟩ := exists_splitting F ((Fibre.max_iff _).mp (Ideal.pow_le_self (by decide : 2 ≠ 0) d))
  exact ⟨(residue src h d e hb).some.symm.trans (residue tgt h d t hb).some⟩

variable [CharZero k]

/-- Remove exactly the displayed hyperbolic block. The residual series
may have an arbitrary quadratic part, and the zero degree action is
transported through actual unital dg quasi-isomorphisms. -/
theorem one_block (U : FreeModels k) (src : BRTVon Z) (tgt : BRTVon W)
    (co : Coordinates y w none)
    {f : P k (Rest (axes y w none))} (h : f ≠ 0)
    (d : f ∈ IsLocalRing.maximalIdeal (P k (Rest (axes y w none)))^2)
    (g : F ≠ 0) (s : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (e : R ≃ₐ[k] Hyp f) (t : S ≃ₐ[k] Hyp F)
    (eq : splitF y w none f = F) :
    Nonempty (Route Z.supported W.supported) := by
  subst F
  obtain ⟨r,hr⟩ := exists_splitting f ((Fibre.max_iff _).mp (Ideal.pow_le_self (by decide : 2 ≠ 0) d))
  have hb := raw_split (y:=y) (w:=w) (o:=none) hr
  have hr' := simple_split (y:=y) (w:=w) (o:=none) hb
  let B := block co r
  have ad : Adapted ∅ (raw y w none r) := by simp [Adapted]
  have cm := (fitted co r).modelPrimitive (by simp) ad hb
  let M := free (splitF y w none f)
  let T : M.Obj := B.primitive hb
  have wz : PointRecovery.Morita.Zigzag
      (HExt.model (Layout.simple (raw y w none r) y w none) false)
      (M.dg.atLabel T) := cm
  obtain ⟨a⟩ := src _ h d e
  have ok := a.eligible h d
  obtain ⟨l⟩ := a.full_right h d hr'
  obtain ⟨v⟩ := Assemble.assembled wz
  have pre : M.dg.Pretriangulated := Slice.pre _ _
  obtain ⟨A⟩ := U.pointed (S:=Z) (M:=M) ok pre (Singularity.FullSource.closed s)
    T ((Assemble.reverse l).concat v)
  let q := (A.realizes pre ok).route
  let m : Route (M.hull T) (M.hull (point hb)) := (Route.forward (same_hull B hb)).symm
  exact ⟨q.trans (m.trans (residue tgt g s t hb).some)⟩

theorem one_pair (U : FreeModels k) (src : BRTVon Z) (tgt : BRTVon W)
    (h : F ≠ 0) (d : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (e : R ≃ₐ[k] Hyp F) (t : S ≃ₐ[k] Hyp (BRTV.Hyperbolic.add F)) :
    Nonempty (Route Z.supported W.supported) :=
  one_block U src tgt (standard I) (ren_nz h) (ren_sq d)
    (Hyperbolic.nz h) (Hyperbolic.square d) (e.trans (base_ring F).some) t (actual_pair F)

theorem tower (U : FreeModels k) (geo : GeometricAt k)
    (src : BRTVon Z) (h : F ≠ 0) (d : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (e : R ≃ₐ[k] Hyp F) (n : ℕ) (tgt : BRTVon W) (t : S ≃ₐ[k] rings F n) :
    Nonempty (Route Z.supported W.supported) := by
  induction n generalizing S with
  | zero => exact coincide src tgt h d e t
  | succ n ih =>
    have nz := iterate_nz h n
    have sq := iterate_sq d n
    letI := quotient_local _ sq
    obtain ⟨V,u⟩ := geo _ nz sq
    obtain ⟨r⟩ := ih u AlgEquiv.refl
    obtain ⟨p⟩ := one_pair U u tgt nz sq AlgEquiv.refl t
    exact ⟨r.trans p⟩

open ResidueDual.Node.Chart (Equation)
variable {I' : Type} [Fintype I'] [DecidableEq I']

/-- Theorem 2.1, direct (iii) → (i). The *one* intermediate
singularity category is used at two presentations of the same ring.
Neither the full dg support comparison, Knörrer periodicity, formal
Morse nor a contact witness between the two potentials is assumed. -/
theorem stable_supported (E : Equation k I R) (G : Equation k I' S)
    (U : FreeModels k) (geo : GeometricAt k) (src : BRTVon Z) (tgt : BRTVon W)
    (w : E.StableIsomorphism G) : Nonempty (OnPerfect W.supported Z.supported) := by
  obtain ⟨m,n,⟨a⟩⟩ := w
  have sq := iterate_sq E.sing m
  letI := quotient_local _ sq
  obtain ⟨V,u⟩ := geo _ (iterate_nz E.nz m) sq
  obtain ⟨l⟩ := tower U geo src E.nz E.sing E.coords m u AlgEquiv.refl
  obtain ⟨r⟩ := tower U geo tgt G.nz G.sing G.coords n u a
  obtain ⟨b⟩ := src _ E.nz E.sing E.coords
  obtain ⟨c⟩ := tgt _ G.nz G.sing G.coords
  exact ⟨intrinsicPerf _ (c.eligible G.nz G.sing),intrinsicPerf _ (b.eligible E.nz E.sing),
    r.trans l.symm⟩

#print axioms residue
#print axioms coincide
#print axioms one_block
#print axioms one_pair
#print axioms tower
#print axioms stable_supported
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct
end

