import HigherReconstruction.DiagonalBRTVStrictClosedLiftHZeroDirect31

/-! The same comparison with both Hom carriers lifted. This works
for nonidentity label maps, including a genuine full inclusion. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
open DiagonalClasses (cls onH onH_cls)
universe u v a b c
variable {k : Type u} [Field k] {X : Type a} {Y : Type b}
variable {D : Type c} [_root_.CategoryTheory.Category D]
variable {L : Table.{u,v,a} k X} {M : Table.{u,v,b} k Y} {s : X → Y}
variable (J : Table.StrictConeFunctor31 (liftTable L) (liftTable M) s) (o : D → X)
variable (r : ∀ {A B : D}, (A ⟶ B) → L.ZMap (o A) (o B) 0)
variable (p : ∀ {A B : D}, (A ⟶ B) → M.ZMap (s (o A)) (s (o B)) 0)
variable (r0 : ∀ A : D, r (𝟙 A) = ⟨L.id (o A),L.closed (o A)⟩)
variable (r1 : ∀ {A B C : D} (f : A ⟶ B) (g : B ⟶ C),
  r (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (r g) (r f))
variable (p0 : ∀ A : D, p (𝟙 A) = ⟨M.id (s (o A)),M.closed (s (o A))⟩)
variable (p1 : ∀ {A B C : D} (f : A ⟶ B) (g : B ⟶ C),
  p (f ≫ g) = M.zcomp (zero_add (0:ℤ)) (p g) (p f))

def strictConeLiftedClosedIngressIso31
    (h : ∀ {A B : D} (f : A ⟶ B), (J.map (o A) (o B)).app 0 (ULift.up (r f).val) = ULift.up (p f).val) :
    L.originalFunctor_of_strictClosedZero31 o r r0 r1 ⋙
        (liftTableHZeroUp31 L ⋙ strictConeFunctorHZero31 J) ≅
      M.originalFunctor_of_strictClosedZero31 (fun A => s (o A)) p p0 p1 ⋙ liftTableHZeroUp31 M :=
  NatIso.ofComponents (fun A => Iso.refl (⟨s (o A)⟩ : Table.OriginalHZeroObj31 (liftTable M))) (by
    intro A B f
    let P := L.originalFunctor_of_strictClosedZero31 o r r0 r1 ⋙ (liftTableHZeroUp31 L ⋙ strictConeFunctorHZero31 J)
    let Q := M.originalFunctor_of_strictClosedZero31 (fun A => s (o A)) p p0 p1 ⋙ liftTableHZeroUp31 M
    have hm : P.map f = Q.map f := by
      change onH (J.map (o A) (o B)) 0 (liftHZeroEquiv31 L (o A) (o B)
        (cls (L.hom (o A) (o B)) 0 (r f))) =
        liftHZeroEquiv31 M (s (o A)) (s (o B)) (cls (M.hom (s (o A)) (s (o B))) 0 (p f))
      simp only [liftHZeroEquiv31_cls,onH_cls]
      exact congrArg (cls ((liftTable M).hom (s (o A)) (s (o B))) 0) (Subtype.ext (h f))
    have hr : P.map f ≫ 𝟙 (P.obj B) = P.map f := CategoryTheory.Category.comp_id _
    have hl : 𝟙 (Q.obj A) ≫ Q.map f = Q.map f := CategoryTheory.Category.id_comp _
    exact hr.trans (hm.trans hl.symm))

#print axioms strictConeLiftedClosedIngressIso31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
