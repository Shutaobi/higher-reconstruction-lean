import HigherReconstruction.DiagonalBRTVActualCanonicalSupportOfWholePerf21

/-! Retain the actual compatible pair in the original whole-to-supported
cut. The index is the same compatible-pair subtype used by Slice.restrict;
the dg path and both surjective covers are unchanged. The stronger
witness remembers the diagonal along that path, before applying the
already checked original Yoneda transport. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open SYStalk.OmegaCup31

universe u v w

private theorem originalCutPathRetainsLabel21 {k : Type u} [Field k]
    {J : Type w} {L M : Table.{u,v,w} k J} (h : L.Path M) :
    ∃ p : Route (Category.mk J L) (Category.mk J M), ∀ j : J, p.carries j j := by
  induction h with
  | @right A B F =>
      let e : QuasiEquivalence (Category.mk J A) (Category.mk J B) :=
        ⟨⟨_root_.id,F⟩,fun j => ⟨j,⟨Table.Match.refl _ j⟩⟩⟩
      exact ⟨Route.forward e,fun j => ⟨Table.Match.refl _ j⟩⟩
  | symm _ ih =>
      obtain ⟨p,hp⟩ := ih
      exact ⟨p.symm,hp⟩
  | trans _ _ ih jh =>
      obtain ⟨p,hp⟩ := ih
      obtain ⟨q,hq⟩ := jh
      exact ⟨p.trans q,fun j => ⟨j,hp j,hq j⟩⟩

private theorem originalSliceRetainsCompatiblePairs21 {k : Type u} [Field k]
    {C D : Category.{u,v,w} k} (r : Route C D)
    (P : C.Obj → Prop) (Q : D.Obj → Prop)
    (h : ∀ x y, r.carries x y → (P x ↔ Q y)) :
    ∃ t : Route (Slice.cut C P) (Slice.cut D Q),
      ∀ (x : Subtype P) (y : Subtype Q), r.carries x.val y.val → t.carries x y := by
  let J := {v : Subtype P × Subtype Q // r.carries v.1.val v.2.val}
  let l : J → Subtype P := fun v => v.val.1
  let g : J → Subtype Q := fun v => v.val.2
  have hl : Function.Surjective l := by
    intro x
    obtain ⟨y,hy⟩ := r.total.1 x.val
    exact ⟨⟨(x,⟨y,(h _ _ hy).mp x.property⟩),hy⟩,rfl⟩
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := r.total.2 y.val
    exact ⟨⟨(⟨x,(h _ _ hx).mpr y.property⟩,y),hx⟩,rfl⟩
  have H := r.restrict (fun j => (l j).val) (fun j => (g j).val) (fun j => j.property)
  let a := Slice.cover (Slice.cut C P) l hl
  let b := Slice.cover (Slice.cut D Q) g hg
  obtain ⟨p,hp⟩ := originalCutPathRetainsLabel21 H
  refine ⟨(Route.forward a).symm.trans (p.trans (.forward b)),?_⟩
  intro x y hxy
  let j : J := ⟨(x,y),hxy⟩
  refine ⟨j,?_,⟨j,hp j,?_⟩⟩
  · exact ⟨Table.Match.refl _ x⟩
  · exact ⟨Table.Match.refl _ y⟩

variable {k I J R R' : Type u} [Field k] [Fintype I] [Fintype J]
  [CommRing R] [Algebra k R] [IsLocalRing R]
  [CommRing R'] [Algebra k R'] [IsLocalRing R']
variable {F : P k I} {G : P k J}
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualCanonicalSupportOfWholePerf_tracks21
    (s : Fibre k R F) (t : Fibre k R' G) (a : Affine F) (b : Affine G)
    (pL : ConstructedProjectiveQuartetInputs31 s) (pR : ConstructedProjectiveQuartetInputs31 t)
    (hF : F ≠ 0) (hG : G ≠ 0)
    (sqF : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (sqG : G ∈ IsLocalRing.maximalIdeal (P k J)^2)
    (cL : Hyperbolic.AtClosedPoint (S₀)) (cR : Hyperbolic.AtClosedPoint (T₀))
    (p : OnPerfect (S₀).model (T₀).model)
    (P₀ : PerfModel (S₀).supported) (P₁ : PerfModel (T₀).supported) :
    let r := p.descend (Hyperbolic.singular_ready hF sqF (pL.orlov31 a))
      (Hyperbolic.singular_ready hG sqG (pR.orlov31 b))
    let h := Hyperbolic.supported_ready hF sqF (pL.orlov31 a)
    ∃ g : Route (S₀).supported (T₀).supported,
      ∀ (x : Subtype ((S₀).model.dg.Hull (S₀).residue))
        (y : Subtype ((T₀).model.dg.Hull (T₀).residue)),
        r.carries x.val y.val → g.carries x y ∧
          (g.onPerfect h P₀ P₁).equiv.carries (P₀.yoneda.obj x) (P₁.yoneda.obj y) := by
  let r := p.descend (Hyperbolic.singular_ready hF sqF (pL.orlov31 a))
    (Hyperbolic.singular_ready hG sqG (pR.orlov31 b))
  let h := Hyperbolic.supported_ready hF sqF (pL.orlov31 a)
  obtain ⟨g,hg⟩ := originalSliceRetainsCompatiblePairs21 r
    ((S₀).model.dg.Hull (S₀).residue) ((T₀).model.dg.Hull (T₀).residue)
    (fun _ _ hxy => Hyperbolic.supported_iff cL cR r hxy)
  exact ⟨g,fun x y hxy => ⟨hg x y hxy,g.onPerfect_tracks h P₀ P₁ (hg x y hxy)⟩⟩

#print axioms actualCanonicalSupportOfWholePerf_tracks21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
