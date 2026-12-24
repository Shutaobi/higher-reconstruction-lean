import HigherReconstruction.PaperJoins.Sec053ActualHomEquivalenceUsesDocumentedSingletonUnit

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC

open BarTriangular HHBarMap HHBarMap.DGSide
open OneObjectSourceSlot

variable {k J R : Type} [Field k] [Ring R] [Algebra k R]
variable (M : Model k J R) (hm : ∀ a, M.m [a] = 0)
private abbrev PT (Y : AlgebraDG k) := {p : Words k J →ₗ[k] Y.T // Taylor M Y.W Y.d p}
private abbrev SD (X Y : AlgebraDG k) := StrictDG X.W X.d Y.W Y.d

/-- Ordinary Hom representability detects strict dg morphisms on the *same*
named unit row. It suffices to ask for the mate on basis words. -/
private theorem detectsOnUnit53 {X Y : AlgebraDG k} (r : Words k J →ₗ[k] X.T)
    (E : SD X Y ≃ PT M Y) (mate : ∀ (a : SD X Y) (w : List J),
      (E a).val (word w) = a.alg (r (word w))) (a b : SD X Y)
    (eq : a.alg.toLinearMap.comp r = b.alg.toLinearMap.comp r) : a = b := by
  apply E.injective
  apply Subtype.ext
  apply HHBarMap.ext_word
  intro w
  exact (mate a w).trans ((LinearMap.congr_fun eq (word w)).trans (mate b w).symm)

/-- The maps between the actual signed one-point algebra and any ordinary
COS representing algebra with its own named unit. The two displayed
identities are strict, and each map is unique with the displayed restriction.
No quasi-isomorphism or chosen correspondence between the two targets occurs
in these hypotheses. -/
theorem uniqueSignedUnitComparisonWithPublished53
    (P : AlgebraDG k) (s : PT M P)
    (ap : ∀ Y : AlgebraDG k, SD P Y ≃ PT M Y)
    (mate : ∀ (Y : AlgebraDG k) (h : SD P Y) (w : List J),
      (ap Y h).val (word w) = h.alg (s.val (word w))) :
    let N := signedOnePointSource53 M hm
    let r := signedOnePointUnit53 M hm
    ∃ (f : SD N P) (g : SD P N),
      f.alg.toLinearMap.comp r.val = s.val ∧ g.alg.toLinearMap.comp s.val = r.val ∧
      f.thenMap g = StrictDG.ident N.W N.d ∧ g.thenMap f = StrictDG.ident P.W P.d ∧
      (∀ a : SD N P, a.alg.toLinearMap.comp r.val = s.val → a = f) ∧
      (∀ b : SD P N, b.alg.toLinearMap.comp s.val = r.val → b = g) := by
  let N := signedOnePointSource53 M hm
  let r := signedOnePointUnit53 M hm
  let an := signedActualStrictEquivTaylor53 M hm
  let f := (an P).symm s
  let g := (ap N).symm r
  have fr : f.alg.toLinearMap.comp r.val = s.val := by
    apply HHBarMap.ext_word
    intro w
    exact (signedActualStrictEquiv_word53 M hm P f w).symm.trans
      (congrArg (fun p : PT M P => p.val (word w)) ((an P).apply_symm_apply s))
  have gs : g.alg.toLinearMap.comp s.val = r.val := by
    apply HHBarMap.ext_word
    intro w
    exact (mate N g w).symm.trans
      (congrArg (fun p : PT M N => p.val (word w)) ((ap N).apply_symm_apply r))
  refine ⟨f,g,fr,gs,?_,?_,?_,?_⟩
  · apply detectsOnUnit53 M r.val (an N) (signedActualStrictEquiv_word53 M hm N)
    apply HHBarMap.ext_word
    intro w
    exact (congrArg g.alg (LinearMap.congr_fun fr (word w))).trans (LinearMap.congr_fun gs (word w))
  · apply detectsOnUnit53 M s.val (ap P) (mate P)
    apply HHBarMap.ext_word
    intro w
    exact (congrArg f.alg (LinearMap.congr_fun gs (word w))).trans (LinearMap.congr_fun fr (word w))
  · intro a ha
    exact detectsOnUnit53 M r.val (an P) (signedActualStrictEquiv_word53 M hm P) a f (ha.trans fr.symm)
  · intro b hb
    exact detectsOnUnit53 M s.val (ap N) (mate N) b g (hb.trans gs.symm)

/-- If the two unit rows agree after a strict map, their unary cohomology
maps form the indicated square in every degree, directly on representatives. -/
private theorem sameUnitH_square53 {X Y : AlgebraDG k} (r : PT M X) (s : PT M Y)
    (f : SD X Y) (e : f.alg.toLinearMap.comp r.val = s.val)
    (q : ℤ) (x : Top k M.g q) :
    f.onH (q+1) (classes r.property hm q x) = classes s.property hm q x := by
  apply congrArg ((At.boundaries Y.W Y.d (q+1)).mkQ)
  apply Subtype.ext
  exact LinearMap.congr_fun e (letter (out k M.g q x))

/-- COS Prop. 3.5 is invoked only for its published unit, and the ordinary
adjunction in the same premise identifies the representing object strictly.
Hence the actual signed first coefficient, not an unrelated isomorphism,
is bijective in every degree. No LiteratureAtThePoint53 premise. -/
theorem signedNativeSingleton_bijectiveFromPublishedCOS53
    (published : OriginalZeroIngress.originalCOS35At43 M hm) (q : ℤ) :
    Function.Bijective (nativeSingletonClass53 M hm q) := by
  obtain ⟨P,s,ap,mate,uq⟩ := published
  let r := signedOnePointUnit53 M hm
  obtain ⟨f,g,fr,_gs,fg,_gf,_fu,_gu⟩ :=
    uniqueSignedUnitComparisonWithPublished53 M hm P s ap mate
  have hf : Function.Injective (f.onH (q+1)) := by
    have inv : Function.LeftInverse (g.onH (q+1)) (f.onH (q+1)) := by
      intro y
      rw [← StrictDG.thenMap_H, fg, StrictDG.ident_H]
    exact inv.injective
  have sq (x : Top k M.g q) :
      f.onH (q+1) (nativeSingletonClass53 M hm q x) = classes s.property hm q x :=
    (congrArg (f.onH (q+1)) (signedUnitClass_isDocumentedSingleton53 M hm q x).symm).trans
      (sameUnitH_square53 M hm r s f fr q x)
  constructor
  · intro x y h
    exact (uq q).1 ((sq x).symm.trans ((congrArg (f.onH (q+1)) h).trans (sq y)))
  · intro y
    obtain ⟨x,hx⟩ := (uq q).2 (f.onH (q+1) y)
    exact ⟨x,hf ((sq x).trans hx)⟩

#print axioms uniqueSignedUnitComparisonWithPublished53
#print axioms signedNativeSingleton_bijectiveFromPublishedCOS53
end HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC
end
