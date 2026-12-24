import HigherReconstruction.DiagonalWalkActualHRestriction31
import HigherReconstruction.DiagonalWalkKellerOrdinaryInputs31

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses
universe u v w t a
variable {k : Type u} [Field k]
variable {S : Type w} {T : Type t} {U : Type a}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {N : Table.{u,max u v,a} k U}

def originalFullCompositeTotal25 {F : L.Embedding M} {G : M.Embedding N}
    (q : Total F) (p : Total G) : Total (F.combine G) :=
  fun x y n => (p (F.obj x) (F.obj y) n).comp (q x y n)

theorem originalWalkMapCombine25 (F : L.Embedding M) (G : M.Embedding N)
    {x y : S} (a : Walk L x y) : a.map (F.combine G) = (a.map F).map G := by
  induction a with
  | nil => rfl
  | cons f a ih =>
    simp only [map_cons,ih]
    rfl

/-- Contrary to an arbitrary equality in Ho(B∞), this is strict agreement
on each original signed word, including the empty word, in all degrees. -/
theorem originalRawPullCombine25 {F : L.Embedding M} {G : M.Embedding N}
    (q : Total F) (p : Total G) {r : ℤ} (f : RawTerms31 N r) :
    rawPull31 (originalFullCompositeTotal25 q p) r f = rawPull31 q r (rawPull31 p r f) := by
  funext x y a
  let qg := originalFullCompositeTotal25 q p
  apply (qg x y (a.deg+r)).injective
  calc
    _ = rawCoeff31 f (a.map (F.combine G)) (by rw [deg_map]) := rawPull31_fits qg f a rfl
    _ = rawCoeff31 f ((a.map F).map G) (by rw [deg_map,deg_map]) :=
      term_congr (rawCoeff31 f) (originalWalkMapCombine25 F G a)
    _ = G.push _ _ (a.deg+r)
        (rawCoeff31 (rawPull31 p r f) (a.map F) (by rw [deg_map])) :=
      (rawPull31_fits p f (a.map F) (by rw [deg_map])).symm
    _ = _ := congrArg (G.push _ _ (a.deg+r)) (rawPull31_fits q (rawPull31 p r f) a rfl).symm

theorem originalActualFullPullHCombine25 {F : L.Embedding M} {G : M.Embedding N}
    (q : Total F) (p : Total G) (r : ℤ) (x : H (actualWalkHochschild31 N) r) :
    actualWalkPullH31 (originalFullCompositeTotal25 q p) r x =
      actualWalkPullH31 q r (actualWalkPullH31 p r x) := by
  obtain ⟨z,rfl⟩ := (exacts (actualWalkHochschild31 N) r).mkQ_surjective x
  apply congrArg (cls (actualWalkHochschild31 L) r)
  apply Subtype.ext
  apply Subtype.ext
  exact originalRawPullCombine25 q p z.val.val

#print axioms originalActualFullPullHCombine25
end HigherReconstruction.PointRecovery.Morita.Table.Walk

namespace HigherReconstruction.PointRecovery.Morita
open DiagonalTower DiagonalEnriched Table Table.Walk
universe u v w
variable {k : Type u} [Field k] {C : Category.{u,max u v,0} k}
    {D : Category.{u,max u v,w} k}

namespace OriginalAcrossRight25
private theorem qiId {m : Type u} [Field m] (E : Cochain.{u,v} m) :
    Quasi (Chain.id E) :=
  ⟨fun _ y h => ⟨y,h,0,by rw [map_zero,add_zero]; rfl⟩,fun _ _ _ h => h⟩

def resized (C : Category.{u,max u v,0} k) : Category.{u,max u v,w} k :=
  ⟨ULift.{w} C.Obj,C.dg.full ULift.down⟩

def lifted (F : C.dg.Embedding D.dg) : (resized.{u,v,w} C).dg.Embedding D.dg :=
  ⟨fun a => F.obj a.down,F.arrow.restrict ULift.down⟩

def upLabel (z : C.Obj ⊕ D.Obj) : (ULift.{w} C.Obj) ⊕ D.Obj := z.map ULift.up id
def downLabel (z : (ULift.{w} C.Obj) ⊕ D.Obj) : C.Obj ⊕ D.Obj := z.map ULift.down id

def upGraph (F : C.dg.Embedding D.dg) : (Graph.glue F).Embedding (Graph.glue (lifted F)) where
  obj := upLabel
  arrow := {
    f x y := by cases x <;> cases y <;> exact Chain.id _
    one x := by cases x <;> rfl
    mul {a b c p q n} e x y := by cases a <;> cases b <;> cases c <;> rfl
    quasi x y := by cases x <;> cases y <;> exact qiId _ }

def downGraph (F : C.dg.Embedding D.dg) : (Graph.glue (lifted F)).Embedding (Graph.glue F) where
  obj := downLabel
  arrow := {
    f x y := by cases x <;> cases y <;> exact Chain.id _
    one x := by cases x <;> rfl
    mul {a b c p q n} e x y := by cases a <;> cases b <;> cases c <;> rfl
    quasi x y := by cases x <;> cases y <;> exact qiId _ }

theorem upTotal (F : C.dg.Embedding D.dg) : Total (upGraph F) := by
  intro x y n
  cases x <;> cases y <;> exact Function.bijective_id

theorem downTotal (F : C.dg.Embedding D.dg) : Total (downGraph F) := by
  intro x y n
  cases x <;> cases y <;> exact Function.bijective_id

/-- Literal round-trip on original graph words including empty words,
left, right, and the mixed seam. No quasi-equivalent substitute for W. -/
theorem originalWordRoundTrip (F : C.dg.Embedding D.dg) {x y : C.Obj ⊕ D.Obj}
    (z : Walk (Graph.glue F) x y) : HEq ((z.map (upGraph F)).map (downGraph F)) z := by
  induction z with
  | nil => cases x <;> rfl
  | @cons y z p g t ih =>
    cases x <;> cases y <;> cases z <;>
      exact heq_of_eq (congrArg (fun v => Walk.cons g v) (eq_of_heq ih))

theorem originalGraphRoundTripRaw (F : C.dg.Embedding D.dg) {r : ℤ}
    (b : RawTerms31 (Graph.glue F) r) :
    rawPull31 (upTotal F) r (rawPull31 (downTotal F) r b) = b := by
  rw [← originalRawPullCombine25 (upTotal F) (downTotal F) b]
  funext x y a
  have b₀ := rawPull31_fits (originalFullCompositeTotal25 (upTotal F) (downTotal F)) b a rfl
  have b₁ := originalWalkMapCombine25 (upGraph F) (downGraph F) a
  cases x <;> cases y <;>
    exact b₀.trans (term_congr (eb:=rfl) (rawCoeff31 b) (b₁.trans (eq_of_heq (originalWordRoundTrip F a))))

theorem originalGraphPullSurjective (F : C.dg.Embedding D.dg) (r : ℤ) :
    Function.Surjective (actualWalkPullH31 (upTotal F) r) := by
  intro a
  refine ⟨actualWalkPullH31 (downTotal F) r a,?_⟩
  obtain ⟨z,rfl⟩ := (DiagonalClasses.exacts (actualWalkHochschild31 (Graph.glue F)) r).mkQ_surjective a
  apply congrArg (DiagonalClasses.cls (actualWalkHochschild31 (Graph.glue F)) r)
  apply Subtype.ext
  apply Subtype.ext
  exact originalGraphRoundTripRaw F z.val.val

set_option maxHeartbeats 1400000 in
private theorem rightCompositeEq (F : C.dg.Embedding D.dg) :
    (Graph.right F).combine (upGraph F) = Graph.right (lifted F) := rfl

private theorem restrictAtEqualFunctors {S : Type*} {T : Type*}
    {L : Table.{u,max u v,_} k S} {M : Table.{u,max u v,_} k T}
    {F G : L.Embedding M} (h : F=G) (q : Total F) (p : Total G) (r : ℤ)
    (a : DiagonalClasses.H (actualWalkHochschild31 M) r) :
    actualWalkPullH31 q r a = actualWalkPullH31 p r a := by
  subst G
  rfl

set_option maxHeartbeats 1200000 in
/-- The right leg has the same labels and the same actual signed words;
the upper edge of this square only lifts the small LEFT label universe. -/
theorem originalRightSquare (F : C.dg.Embedding D.dg) (r : ℤ)
    (a : DiagonalClasses.H (actualWalkHochschild31 (Graph.glue (lifted F))) r) :
    actualWalkPullH31 (L:=D.dg) (M:=Graph.glue F) (A:=Graph.right F)
      (Hoch.right_total F) r
      (actualWalkPullH31 (L:=Graph.glue F) (M:=Graph.glue (lifted F)) (A:=upGraph F) (upTotal F) r a) =
      actualWalkPullH31 (L:=D.dg) (M:=Graph.glue (lifted F)) (A:=Graph.right (lifted F))
        (Hoch.right_total (lifted F)) r a :=
  (originalActualFullPullHCombine25 (Hoch.right_total F) (upTotal F) r a).symm.trans
    (restrictAtEqualFunctors (rightCompositeEq F)
      (originalFullCompositeTotal25 (Hoch.right_total F) (upTotal F)) (Hoch.right_total (lifted F)) r a)

end OriginalAcrossRight25

namespace Hoch
open OriginalAcrossRight25

set_option maxHeartbeats 1200000 in
/-- Removes the across-size right input from the native Standard: only the
large, same-size ordinary Keller instance is used, on the actual lifted
graph; the just-proved original right square and surjectivity transport it. -/
theorem originalAcrossRightKellerFromLargeSameSize25
    (K : OrdinaryKellerGraphLaw31.{u,v,w} k) : LiteralKellerAcrossRight31.{u,v,w} k := by
  intro C D F r
  have b := (K.right (lifted F)).toActual r
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := originalGraphPullSurjective F r x
    obtain ⟨y,rfl⟩ := originalGraphPullSurjective F r y
    exact congrArg (actualWalkPullH31 (upTotal F) r)
      (b.injective ((originalRightSquare F r x).symm.trans (h.trans (originalRightSquare F r y))))
  · intro y
    obtain ⟨x,h⟩ := b.surjective y
    exact ⟨actualWalkPullH31 (upTotal F) r x,(originalRightSquare F r x).trans h⟩

/-- Reverse the already checked two *isomorphisms* of cohomology, without
taking a section of the full-subcategory restriction, to reconstruct
the paper terminal's *ordinary* (not just its native Standard) input. -/
theorem ordinaryOriginalRestrictionBijectiveOfNative25
    {S : Type*} {T : Type*} {L : Table.{u,max u v,_} k S}
    {M : Table.{u,max u v,_} k T} {F : L.Embedding M}
    (q : Total F) (r : ℤ) (h : Function.Bijective (actualWalkPullH31 q r)) :
    Function.Bijective (nativeOrdinaryLowenTensorPullH31 q r) := by
  let eL := (nativeHochActualTensorH31 L r).trans (nativeOrdinaryLowenTensorParityH31 L r)
  let eM := (nativeHochActualTensorH31 M r).trans (nativeOrdinaryLowenTensorParityH31 M r)
  have hn (a : DiagonalClasses.H (actualWalkHochschild31 M) r) :
      eL (actualWalkPullH31 q r a) = nativeOrdinaryLowenTensorPullH31 q r (eM a) := by
    change nativeOrdinaryLowenTensorParityH31 L r (nativeHochActualTensorH31 L r (actualWalkPullH31 q r a)) =
      nativeOrdinaryLowenTensorPullH31 q r (nativeOrdinaryLowenTensorParityH31 M r (nativeHochActualTensorH31 M r a))
    rw [nativeHochActualTensorH_natural31,nativeOrdinaryLowenTensorParityH_natural31]
  constructor
  · intro x y he
    obtain ⟨x,rfl⟩ := eM.surjective x
    obtain ⟨y,rfl⟩ := eM.surjective y
    exact congrArg eM (h.injective (eL.injective ((hn x).trans (he.trans (hn y).symm))))
  · intro y
    obtain ⟨y,rfl⟩ := eL.surjective y
    obtain ⟨x,rfl⟩ := h.surjective y
    exact ⟨eM x,(hn x).symm⟩

theorem originalAcrossOrdinaryKellerFromLargeSameSize25
    (K : OrdinaryKellerGraphLaw31.{u,v,w} k) :
    LiteralKellerOrdinaryAcrossRight31.{u,v,w} k := by
  intro C D F r
  exact ordinaryOriginalRestrictionBijectiveOfNative25 (right_total F) r
    (originalAcrossRightKellerFromLargeSameSize25 K F r)

#print axioms originalAcrossOrdinaryKellerFromLargeSameSize25
#print axioms originalAcrossRightKellerFromLargeSameSize25
end Hoch
end HigherReconstruction.PointRecovery.Morita
end
