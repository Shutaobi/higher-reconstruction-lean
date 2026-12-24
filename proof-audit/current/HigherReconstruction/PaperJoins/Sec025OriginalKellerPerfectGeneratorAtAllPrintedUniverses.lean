import HigherReconstruction.DiagonalBRTVNativeSingletonRightCone31
import HigherReconstruction.DiagonalBRTVHull
import HigherReconstruction.DiagonalWalkLiteralKellerMarkedTensor31

/-! Unlike the homotopy-category donor whose object and Hom universes are
equal, this operates on the actual ModuleR (singletonRightSource31 L) with
the original universes independent. The cone is DiagonalRight.coneOf, and
weak equivalence means an actual natural objectwise quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalTower DiagonalWeights DiagonalEnriched
open DiagonalClasses (cls cls_eq exacts)
universe u v w
variable {k : Type u} [Field k]
variable {Q : Source.{u,v,w} k} {S : Type w} {L : Table.{u,v,w} k S}

structure RightGradedSameSource25 (A B : ModuleR Q) (j : ℤ) where
  app : ∀ (T : Q.Obj) (n t : ℤ), j+n=t → (A.c T).X n →ₗ[k] (B.c T).X t
  natural : ∀ {U V : Q.Obj} {n q s t z : ℤ} (a : n+q=s) (b : j+n=t)
    (c : j+s=z) (d : t+q=z) (g : (Q.arrows U V).X q) (x : (A.c V).X n),
    app U s z c (A.act n q s a g x) = B.act t q z d g (app V n t b x)

def RightGradedSameSource25.Closed {j : ℤ} {A B : ModuleR Q}
    (f : RightGradedSameSource25 A B j) : Prop :=
  ∀ (T : Q.Obj) (n t : ℤ) (e : j+n=t) (a : (A.c T).X n),
    (B.c T).d t (f.app T n t e a) =
      twist j (f.app T (n+1) (t+1) (by omega) ((A.c T).d n a))

/-- Explicit degree-j retract up to *a single homogeneous module homotopy*.
Shifted closed maps are written as unshifted homogeneous maps. -/
def AdjacentRightGrSplit25 (A B : ModuleR Q) (j : ℤ) : Prop :=
  ∃ (i : RightGradedSameSource25 A B j) (p : RightGradedSameSource25 B A (-j))
      (h : RightGradedSameSource25 A A (-1)),
    i.Closed ∧ p.Closed ∧ ∀ (T : Q.Obj) (n : ℤ) (a : (A.c T).X (n+1)),
    (A.c T).d n (h.app T (n+1) n (by omega) a) =
      (p.app T (j+(n+1)) (n+1) (by omega) (i.app T (n+1) _ rfl a) - a) +
      twist (-1) (h.app T ((n+1)+1) (n+1) (by omega) ((A.c T).d (n+1) a))

def rightYonedaHomogeneousEveryUniverse25 {X Y : S} {j : ℤ} (z : (L.hom X Y).X j) :
    RightGradedSameSource25 (singletonRightRep31 L X) (singletonRightRep31 L Y) j where
  app _ _ _ e := L.m e z
  natural a b c d g x := (L.reassoc b d a c z x g).symm

theorem rightYonedaHomogeneousClosedEveryUniverse25 {X Y : S} {j : ℤ} (z : L.ZMap X Y j) :
    (rightYonedaHomogeneousEveryUniverse25 (L:=L) z.val).Closed := by
  intro T n t e a
  change (L.hom T Y).d t (L.m e z.val a) =
    twist j (L.m (show j+(n+1)=t+1 by omega) z.val ((L.hom T X).d n a))
  rw [L.leibniz,show (L.hom X Y).d j z.val = 0 from z.property,
    map_zero,LinearMap.zero_apply,zero_add]

theorem rightYonedaRetractEveryUniverse25 {X Y : S} {j : ℤ} (s : L.GrSplit X Y j) :
    AdjacentRightGrSplit25 (singletonRightRep31 L X) (singletonRightRep31 L Y) j := by
  obtain ⟨i₀,p₀,h₀⟩ := s
  obtain ⟨i,rfl⟩ := (exacts (L.hom X Y) j).mkQ_surjective i₀
  obtain ⟨p,rfl⟩ := (exacts (L.hom Y X) (-j)).mkQ_surjective p₀
  rw [comp_cls,ident] at h₀
  obtain ⟨h,hh⟩ := (boundary_at (D:=L.hom X X) (n:=(-1:ℤ)) _).mp ((cls_eq _ _).mp h₀)
  change (L.hom X X).d (-1) h = L.m (neg_add_cancel j) p.val i.val - L.id X at hh
  refine ⟨rightYonedaHomogeneousEveryUniverse25 i.val, rightYonedaHomogeneousEveryUniverse25 p.val,
    rightYonedaHomogeneousEveryUniverse25 h, rightYonedaHomogeneousClosedEveryUniverse25 i,
    rightYonedaHomogeneousClosedEveryUniverse25 p, ?_⟩
  intro T n a
  change (L.hom T X).X (n+1) at a
  change (L.hom T X).d n (L.m (show (-1:ℤ)+(n+1)=n by omega) h a) =
    (L.m (show -j+(j+(n+1))=n+1 by omega) p.val (L.m rfl i.val a) - a) +
    twist (-1) (L.m (show (-1:ℤ)+((n+1)+1)=n+1 by omega) h ((L.hom T X).d (n+1) a))
  rw [L.leibniz,hh,map_sub,LinearMap.sub_apply]
  exact congrArg₂ HAdd.hAdd
    (congrArg₂ HSub.hSub
      (L.reassoc (neg_add_cancel j) (zero_add (n+1)) rfl
        (show -j+(j+(n+1))=n+1 by omega) p.val i.val a)
      (L.unit (a:=T) (b:=X) (p:=n+1) a).1)
    rfl

/-- Membership in the intersection of all genuine right-module classes
closed under actual cones, derived isomorphisms in the indicated direction,
and actual degree-shifted homotopy summands. -/
def AllRightPerfectMembership25 (G M : ModuleR Q) : Prop :=
  ∀ (P : ModuleR Q → Prop), P G →
    (∀ {A B : ModuleR Q} {j : ℤ}, AdjacentRightGrSplit25 A B j → P B → P A) →
    (∀ {A B : ModuleR Q} (f : Natural A B), P A → P B → P (coneOf f)) →
    (∀ {A B : ModuleR Q} (f : Natural A B), f.QuasiIso → P A → P B) → P M

theorem originalRepresentableGeneratedInTrueRightModules25 {K X : S} (h : L.Hull K X) :
    AllRightPerfectMembership25 (singletonRightRep31 L K) (singletonRightRep31 L X) := by
  intro P hK hS hC hQ
  induction h with
  | base => exact hK
  | @summand X Y j e _ ih => exact hS (rightYonedaRetractEveryUniverse25 e) ih
  | @cone X Y Z e _ _ hX hY =>
    obtain ⟨c,hc⟩ := e
    exact hQ c.singletonRightConeComparison31 (c.singletonRightConeComparison_quasi_iff31.mpr hc)
      (hC (singletonRightPost31 c.f) hX hY)

end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk
universe u v
variable {k : Type u} [Field k]

/-- Published Keller restricted only to its genuine perfect-generator
and actual degreewise-full inclusion of the original one-object category. -/
def KellerActualRepGeneratesOrdinaryRestriction25 (k : Type u) [Field k] : Prop :=
  ∀ {C : Category.{u,max u v,(max u v)+1} k} {U : DiagonalDGA.Algebra.{u,max u v} k}
    (F : (Table.single U).Embedding C.dg) (q : Total F),
    (∀ X : C.Obj, Table.AllRightPerfectMembership25
      (Table.singletonRightRep31 C.dg (F.obj ())) (Table.singletonRightRep31 C.dg X)) →
    ∀ r : ℤ, Function.Bijective (nativeOrdinaryLowenTensorPullH31 q r)

theorem kellerActualRepGenerates_to_frozenSplitGeneration25
    (K : KellerActualRepGeneratesOrdinaryRestriction25.{u,v} k) :
    LiteralKellerOrdinarySplitGeneration31.{u,v} k := by
  intro C U F q gen
  exact K F q (fun X => Table.originalRepresentableGeneratedInTrueRightModules25 (gen X))

#print axioms Table.rightYonedaRetractEveryUniverse25
#print axioms Table.originalRepresentableGeneratedInTrueRightModules25
#print axioms kellerActualRepGenerates_to_frozenSplitGeneration25
end HigherReconstruction.PointRecovery.Morita.Hoch
end
