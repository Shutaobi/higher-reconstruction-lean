import HigherReconstruction.HHBCKQuasi
import HigherReconstruction.HHBCFaithful
import HigherReconstruction.HHBCKSuspension
import HigherReconstruction.HHBCKSpace
import HigherReconstruction.HHBCKRestriction
import HigherReconstruction.HHBCKProjectiveRead
import Mathlib.CategoryTheory.Functor.FullyFaithful
import HigherReconstruction.HHBCKBCLStatement
import HigherReconstruction.HHBCLocalization

/-! Agreement of the BCL cycle test with the literal localization
predicate, on actual maps of right dg modules. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open CategoryTheory HHBarMap HHBarMap.DGSide HHBarMap.LiteralK
universe u
variable {k A Q I Y : Type u} [Field k] [Ring A] [Algebra k A] [Ring Q] [Algebra k Q]
  {N : Model k I A} {P : DGSide N Q} [AddCommGroup Y] [Module k Y]

def pack (V : Target P Y) (h : DirectSum.IsInternal V.weight) : Obj P where
  V := Y
  dg := V
  spans := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top V.weight).mp h).2
  independent := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top V.weight).mp h).1

variable {V W : Obj P} {l : V.V →ₗ[k] W.V} (h : QIso V.dg W.dg l)

def qisoClosed : Closed V W where
  f := l
  graded := ⟨h.right,fun i x hx => by rw [add_zero]; exact h.grade i x hx⟩
  chain := h.chain

theorem qiso_quasi : quasi P (asClass (qisoClosed (V:=V) (W:=W) h)) := by
  intro i
  let f := qisoClosed (V:=V) (W:=W) h
  change Function.Bijective (f.onH i)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨z,rfl⟩ := (At.boundaries V.dg.weight V.dg.δ i).mkQ_surjective x
    intro e
    change (At.boundaries W.dg.weight W.dg.δ i).mkQ (f.cycles i z) = 0 at e
    exact (At.zero_iff _).mpr
      (h.reflect i z.val z.property.1 z.property.2 ((At.zero_iff _).mp e))
  · intro x
    obtain ⟨y,rfl⟩ := (At.boundaries W.dg.weight W.dg.δ i).mkQ_surjective x
    obtain ⟨z,hz,cz,b,hb,eb⟩ := h.lift i y.val y.property.1 y.property.2
    let z' : At.cycles V.dg.weight V.dg.δ i := ⟨z,hz,cz⟩
    refine ⟨(At.boundaries V.dg.weight V.dg.δ i).mkQ z',?_⟩
    change (At.boundaries W.dg.weight W.dg.δ i).mkQ (f.cycles i z') =
      (At.boundaries W.dg.weight W.dg.δ i).mkQ y
    symm
    rw [← sub_eq_zero,← map_sub]
    exact (At.zero_iff _).mpr ⟨b,hb,eb⟩

#print axioms pack
#print axioms qiso_quasi
end HigherReconstruction.PeifferBar.NCCR.BCL
end

/-! Signed conversion between actual degree p+1 cocycles and morphisms
to the p+1 shift, including the degree p boundary convention of §5. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open CategoryTheory HHBarMap HHBarMap.LiteralK BarCoderivation BarDesuspension
universe u
variable {k A Q I : Type u} [Field k] [Ring A] [Algebra k A] [Ring Q] [Algebra k Q]
  {N : Model k I A} {P : DGSide N Q} {V W : Obj P}

def degreeClosed {p : ℤ} {f : V.V →ₗ[k] W.V} (h : Cycle V.dg W.dg p f) :
    Closed V (HHBarMap.LiteralK.shifted p W) where
  f := f
  graded := ⟨h.1.1,fun i x hx => by rw [add_zero]; exact h.1.2 i x hx⟩
  chain x := by
    have e := LinearMap.congr_fun h.2 x
    change W.dg.δ (f x) - koszulSign k p • f (V.dg.δ x) = 0 at e
    change koszulSign k p • W.dg.δ (f x) = f (V.dg.δ x)
    rw [sub_eq_zero.mp e,sign_smul_involutive]

theorem closedDegree (p : ℤ) (f : Closed V (HHBarMap.LiteralK.shifted p W)) :
    Cycle V.dg W.dg p f.f := by
  refine ⟨⟨f.graded.1,fun i x hx => ?_⟩,?_⟩
  · have h := f.graded.2 i x hx
    rw [add_zero] at h
    exact h
  · apply LinearMap.ext
    intro x
    let a : V.V →ₗ[k] W.V := f.f
    have e := f.chain x
    change koszulSign k p • W.dg.δ (a x) = a (V.dg.δ x) at e
    change W.dg.δ (a x) - koszulSign k p • a (V.dg.δ x) = 0
    rw [← e,sign_smul_involutive,sub_self]

theorem signed_primitive (p : ℤ) (a : V.V →ₗ[k] W.V) (x : V.V) :
    HomD V.dg W.dg p (koszulSign k (p+1) • a) x =
      koszulSign k (p+1) • W.dg.δ (a x) + a (V.dg.δ x) := by
  change W.dg.δ (koszulSign k (p+1) • a x) -
    koszulSign k p • (koszulSign k (p+1) • a (V.dg.δ x)) = _
  rw [map_smul,← neg_sign,neg_smul,neg_smul,smul_neg,sign_smul_involutive,sub_neg_eq_add]

theorem class_degree_iff (p : ℤ) (f g : Closed V (HHBarMap.LiteralK.shifted (p+1) W)) :
    asClass f = asClass g ↔ Null V.dg W.dg p (f.f - g.f) := by
  rw [class_eq_iff]
  constructor
  · rintro ⟨a,ha,e⟩
    refine ⟨koszulSign k (p+1) • a,⟨fun x q => ?_,fun i x hx => ?_⟩,?_⟩
    · change koszulSign k (p+1) • a (V.dg.action.act q x) =
        W.dg.action.act q (koszulSign k (p+1) • a x)
      rw [map_smul]
      exact congrArg (fun y : W.V => koszulSign k (p+1) • y) (ha.1 x q)
    · have h : a x ∈ W.dg.weight (i+(-1)+(p+1)) := ha.2 i x hx
      rw [show i+(-1)+(p+1)=i+p by omega] at h
      exact Submodule.smul_mem _ _ h
    · apply LinearMap.ext
      intro x
      rw [signed_primitive (V:=V) (W:=W)]
      exact (e x).symm
  · rintro ⟨b,hb,e⟩
    refine ⟨koszulSign k (p+1) • b,⟨fun x q => ?_,fun i x hx => ?_⟩,fun x => ?_⟩
    · change koszulSign k (p+1) • b (V.dg.action.act q x) =
        W.dg.action.act q (koszulSign k (p+1) • b x)
      rw [map_smul,hb.1]
    · change koszulSign k (p+1) • b x ∈ W.dg.weight (i+(-1)+(p+1))
      rw [show i+(-1)+(p+1)=i+p by omega]
      exact Submodule.smul_mem _ _ (hb.2 i x hx)
    · have h := signed_primitive (V:=V) (W:=W) p (koszulSign k (p+1) • b) x
      rw [sign_smul_involutive,e] at h
      exact h

theorem zero_degree_iff (p : ℤ) (f : Closed V (HHBarMap.LiteralK.shifted (p+1) W)) :
    asClass f = asClass zeroClosed ↔ Null V.dg W.dg p f.f := by
  rw [class_degree_iff]
  let a : V.V →ₗ[k] W.V := f.f
  change Null V.dg W.dg p (a - 0) ↔ Null V.dg W.dg p a
  rw [sub_zero]

#print axioms degreeClosed
#print axioms closedDegree
#print axioms signed_primitive
#print axioms class_degree_iff
#print axioms zero_degree_iff
end HigherReconstruction.PeifferBar.NCCR.BCL
end

/-! A map of right dg modules that becomes an isomorphism provides
the denominator when a restricted source is no longer projective. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL.Arrow
open CategoryTheory HHBarMap HHBarMap.LiteralK
universe u
variable {k Λ A Q R B I : Type u} [Field k]
  [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  [Ring Q] [Algebra k Q]
  {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}
  (j : Arrow D P) {V W : Obj P} {Z : Obj D}
  (l : Z ⟶ j.pullObj V) (q : quasi D l)

theorem read_square (f : V ⟶ W) :
    (L D).map (l ≫ j.restrictK.map f) =
      (L D).map l ≫ j.restrictD.map ((L P).map f) := by
  rw [Functor.map_comp,j.restrictD_map]

include q in
theorem read_full_faithful (ff : j.restrictD.FullyFaithful)
    (v : V.dg.KProjective) (z : Z.dg.KProjective) (W : Obj P) :
    Function.Bijective (fun f : V ⟶ W => l ≫ j.restrictK.map f) := by
  letI : IsIso ((L D).map l) := MorphismProperty.Q_inverts (quasi D) l q
  have rv := projective_read (K:=V) v W
  have rz := projective_read (K:=Z) z (j.pullObj W)
  have b := ff.map_bijective ((L P).obj V) ((L P).obj W)
  constructor
  · intro f g h
    apply rv.injective
    apply b.injective
    apply (cancel_epi ((L D).map l)).mp
    rw [← j.read_square l,← j.read_square l]
    exact congrArg (fun a : Z ⟶ j.pullObj W => (L D).map a) h
  · intro g
    obtain ⟨a,ha⟩ := b.surjective (inv ((L D).map l) ≫ (L D).map g)
    obtain ⟨f,hf⟩ := rv.surjective a
    change (L P).map f = a at hf
    refine ⟨f,rz.injective ?_⟩
    change (L D).map (l ≫ j.restrictK.map f) = (L D).map g
    rw [j.read_square,hf,ha,IsIso.hom_inv_id_assoc]

#print axioms read_square
#print axioms read_full_faithful
end HigherReconstruction.PeifferBar.NCCR.BCL.Arrow
end

/-! The cycle-lifting and boundary-reflection properties follow from
ordinary categorical full faithfulness. No restricted source is presumed
projective; an arbitrary quasi-isomorphic K-projective is used. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL.Arrow
open CategoryTheory HHBarMap HHBarMap.LiteralK
universe u
variable {k Λ A Q R B I : Type u} [Field k]
  [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  [Ring Q] [Algebra k Q]
  {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}
  (j : Arrow D P) {V : Obj P} {Z : Obj D}
  (l : Closed Z (j.pullObj V)) (q : quasi D (asClass l))
  (ff : j.restrictD.FullyFaithful) (v : V.dg.KProjective) (z : Z.dg.KProjective)
  (W : Obj P) (p : ℤ)

include q ff v z

theorem cycle_lift (g : Z.V →ₗ[k] W.V) (hg : Cycle Z.dg (j.pull W.dg) (p+1) g) :
    ∃ f : V.V →ₗ[k] W.V, Cycle V.dg W.dg (p+1) f ∧
      Null Z.dg (j.pull W.dg) p (g - f.comp l.f) := by
  let G := degreeClosed (V:=Z) (W:=j.pullObj W) hg
  have b := j.read_full_faithful (V:=V) (asClass l) q ff v z (HHBarMap.LiteralK.shifted (p+1) W)
  obtain ⟨f,e⟩ := b.surjective (asClass G)
  induction f using Quotient.inductionOn with
  | _ f =>
    refine ⟨f.f,closedDegree (V:=V) (W:=W) (p+1) f,?_⟩
    exact (class_degree_iff (V:=Z) (W:=j.pullObj W) p G
      (l.comp (j.pullClosed f))).mp e.symm

theorem cycle_reflect (f : V.V →ₗ[k] W.V) (hf : Cycle V.dg W.dg (p+1) f)
    (h : Null Z.dg (j.pull W.dg) p (f.comp l.f)) : Null V.dg W.dg p f := by
  let F := degreeClosed (V:=V) (W:=W) hf
  have b := j.read_full_faithful (V:=V) (asClass l) q ff v z (HHBarMap.LiteralK.shifted (p+1) W)
  apply (zero_degree_iff (V:=V) (W:=W) p F).mp
  apply b.injective
  have e := (zero_degree_iff (V:=Z) (W:=j.pullObj W) p
    (l.comp (j.pullClosed F))).mpr h
  change asClass (l.comp (j.pullClosed F)) =
    asClass (l.comp (j.pullClosed (zeroClosed : Closed V (HHBarMap.LiteralK.shifted (p+1) W))))
  refine e.trans (congrArg asClass (Closed.ext ?_))
  exact (LinearMap.zero_comp l.f).symm

#print axioms cycle_lift
#print axioms cycle_reflect
end HigherReconstruction.PeifferBar.NCCR.BCL.Arrow
end

/-! §5: the sole BCL hypothesis is the published functorial assertion
for the universal tagged dg quotient. Neither full faithfulness on chosen
resolutions nor any Hom, Ext or Hochschild comparison is hypothesized. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open CategoryTheory HHBarMap HHBarMap.LiteralK
universe u

variable {k Λ A Q R B I : Type u} [Field k]
  [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  [Ring Q] [Algebra k Q]
  {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}

theorem Arrow.fullyFaithful_of_derived (j : Arrow D P) (ff : j.restrictD.FullyFaithful) :
    FullyFaithful j := by
  intro X Y Z _ _ _ _ _ _ V W L hiV hiW hiL pv pl f h p
  let V' := pack V hiV
  let W' := pack W hiW
  let L' := pack L hiL
  let l := qisoClosed (V:=L') (W:=j.pullObj V') h
  have q := qiso_quasi (V:=L') (W:=j.pullObj V') h
  exact ⟨j.cycle_lift (V:=V') (Z:=L') l q ff pv pl W' p,
    j.cycle_reflect (V:=V') (Z:=L') l q ff pv pl W' p⟩

theorem native_to_bcl (ff : NativeBCL k) : BraunChuangLazarev k := by
  intro Λ R A Q B I _ _ _ _ _ _ _ _ M N D P j e t h
  obtain ⟨b⟩ := ff j e t h
  exact j.fullyFaithful_of_derived b

#print axioms Arrow.fullyFaithful_of_derived
#print axioms native_to_bcl
end HigherReconstruction.PeifferBar.NCCR.BCL
end
