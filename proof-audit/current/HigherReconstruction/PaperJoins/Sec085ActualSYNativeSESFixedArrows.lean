import HigherReconstruction.PaperJoins.Sec085NativeSYStalkQProjectionMatch

/- The actual stalk SES in the canonical singular-Yoneda model, with BOTH
specified module maps. The quotient stalk is reached via the real
quasi-isomorphism of the literal cone; the target inclusion reads p, not
an unrelated choice of morphism with the same endpoints. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita BoundedCoh BoundedQuotient StalkBounded
open DiagonalTower (Chain Quasi)
open DiagonalClasses (cls_pick)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : Coh R}
variable (i : A.M →ₗ[R] B.M) (p : B.M →ₗ[R] C.M)
set_option autoImplicit false
set_option maxRecDepth 14500
set_option maxHeartbeats 2700000

local notation "T" => actualSYTable31 k (R:=R)
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
local notation "P" => actualNativeTestPeriodicCat31 T

theorem nativeSYStalkRetargetSecondClass85
    (h₀ : ∀ a, p (i a)=0) (m : (T).Match (ordinaryStalkCone31 i) (object C))
    (hm : Table.degreeZero m.f =
      (actualSYReferenceFromBounded31 k (R:=R)).map
        (show ordinaryStalkCone31 i ⟶ object C from ordinaryStalkConeProjection31 i p h₀)) :
    Table.degreeZero ((nativeSYStalkOriginalTest85 k i).replaceConeVertex85 m.f).i =
      (S).coh.fromMap (M:=B) (N:=C) p := by
  let F := actualSYReferenceFromBounded31 k (R:=R)
  change DiagonalClasses.cls ((T).hom (object B) (object C)) 0
    ((T).zcomp (zero_add (0:ℤ)) m.f (nativeSYStalkOriginalTest85 k i).i) = _
  rw [← (T).comp_cls]
  change (T).comp (zero_add (0:ℤ)) (Table.degreeZero m.f)
    (Table.degreeZero (nativeSYStalkOriginalTest85 k i).i) = _
  rw [hm,nativeSYStalkOriginalTargetClass85]
  change F.map (nativeSYStalkTargetIn85 i) ≫
    F.map (ordinaryStalkConeProjection31 i p h₀) = _
  rw [← Functor.map_comp,nativeSYStalkTargetIn_projection85 i p h₀]
  rfl

/-- Keep the same three actual labels and both actual degree-zero
classes. All preceding lemmas produce this witness, not a generic cone. -/
theorem nativeSYStalkSESTestWithArrows85
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hker : ∀ b, p b=0 ↔ ∃ a, i a=b) :
    ∃ c : (T).Test (object A) (object B) (object C), c.represents ∧
      Table.degreeZero c.f = (S).coh.fromMap (M:=A) (N:=B) i ∧
      Table.degreeZero c.i = (S).coh.fromMap (M:=B) (N:=C) p := by
  have h₀ : ∀ a, p (i a)=0 := fun a => (hker _).mpr ⟨a,rfl⟩
  let m := nativeSYStalkQProjectionMatch85 k i p h₀ hi hp (fun b hb => (hker b).mp hb)
  have hm := nativeSYStalkQProjectionMatchClass85 k i p h₀ hi hp
    (fun b hb => (hker b).mp hb)
  exact ⟨(nativeSYStalkOriginalTest85 k i).replaceConeVertex85 m.f,
    (nativeSYStalkOriginalTest85 k i).replaceConeVertexRepresents85
      (nativeSYStalkOriginalTestRepresents85 k i) m,
    nativeSYStalkOriginalTestFirst85 k i,
    nativeSYStalkRetargetSecondClass85 k i p h₀ m hm⟩

theorem actualSYNativeStalkSESFixedArrows85
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hker : ∀ b, p b = 0 ↔ ∃ a, i a = b) :
    ∃ d : (P).Hom (object C) (object A),
      (P).Triangle
        (actualNativeTestPeriodicGrade31 (T) (object A) (object B) 0
          ((S).coh.fromMap (M:=A) (N:=B) i)).val
        (actualNativeTestPeriodicGrade31 (T) (object B) (object C) 0
          ((S).coh.fromMap (M:=B) (N:=C) p)).val d := by
  obtain ⟨t,ht,hi',hp'⟩ := nativeSYStalkSESTestWithArrows85 k i p hi hp hker
  refine ⟨(actualNativeTestPeriodicGrade31 (T) (object C) (object A) (0+1)
    (actualNativeTestConnectingClass31 t ht)).val,?_⟩
  rw [← hi',← hp']
  exact nativeTestPeriodicTriangle21 t ht

#print axioms nativeSYStalkRetargetSecondClass85
#print axioms nativeSYStalkSESTestWithArrows85
#print axioms actualSYNativeStalkSESFixedArrows85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
