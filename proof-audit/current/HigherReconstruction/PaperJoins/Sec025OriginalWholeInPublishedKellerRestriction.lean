import HigherReconstruction.PaperJoins.Sec025ActualOrdinaryRestrictionBothColoursSameGraph
import HigherReconstruction.DiagonalPaintUnits

/-! Apply Keller's published comparison at one LITERAL generator inclusion.
The one external input below is on the ordinary product complexes at wholeIn.
It says nothing about the bar coordinates, characters, other charts or Panels. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.AmbientOrdinary25
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} {F : L.Embedding M}

/-- The index is the native shifted p; these are ORDINARY degree p+1 cycles. -/
abbrev ordinaryClosedAt25 (L : Table.{u,v,w} k S) (p : ℤ) :=
  {a : Product L (p+1) // OrdinaryClosed a}

def ordinaryDifferencePrimitive25 (p : ℤ) (a b : ordinaryClosedAt25 L p) : Prop :=
  ∃ h : Product L p, ∀ {x y : S} {n : ℤ} (w : Walk L x y) (e : w.deg+p=n),
    terms a.val w (n:=n+1) (by omega) - terms b.val w (n:=n+1) (by omega) =
      ordinaryDifferential (terms h) w e

/-- Quotient by the relations generating ordinary cohomology. No finiteness
or support in the set of arities is imposed. -/
abbrev ordinaryHHQuot25 (L : Table.{u,v,w} k S) (p : ℤ) :=
  Quot (ordinaryDifferencePrimitive25 (L:=L) p)

/-- Literal §4.3 restriction, now between the TWO ordinary cohomology sets;
in particular neither endpoint initially uses a coderivation quotient. -/
def ordinaryHHPull25 (q : Walk.Total F) (p : ℤ) :
    ordinaryHHQuot25 M p → ordinaryHHQuot25 L p := Quot.lift
  (fun a : ordinaryClosedAt25 M p => Quot.mk (ordinaryDifferencePrimitive25 (L:=L) p)
    ⟨actualOrdinaryFullPull25 q a.val,actualOrdinaryFullPull_closed25 q _ a.property⟩)
  (by
    intro a b ab
    obtain ⟨h,eh⟩ := ab
    apply Quot.sound
    refine ⟨actualOrdinaryFullPull25 q h,?_⟩
    intro x y n w e
    apply (q x y (n+1)).injective
    rw [map_sub,actualOrdinaryFullPull_read25 q a.val w,actualOrdinaryFullPull_read25 q b.val w,
      actualOrdinaryFullPull_differential25]
    exact eh (w.map F) (by rw [Walk.deg_map,e]))

/-- A boundary has exact empty term on the actual object. Descend the
evaluation itself, so later injectivity never has to select primitives. -/
def ordinaryHHZeroHead25 (L : Table.{u,v,w} k S) (j : S) : ordinaryHHQuot25 L (-1) →
    DiagonalClasses.H (L.hom j j) 0 := Quot.lift
  (fun a : ordinaryClosedAt25 L (-1) => Table.degreeZero ((ordinaryToWalkCycle a.val a.property).jet.z j))
  (by
    intro a b ab
    obtain ⟨h,eh⟩ := ab
    exact (DiagonalClasses.cls_eq _ _).mpr
      ((ordinaryPrimitive_to_actualCohomologous a.val b.val h a.property b.property eh).head_exact j))

end HigherReconstruction.PointRecovery.Morita.Table.Walk.AmbientOrdinary25

namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open PointRecovery.Morita Table.Walk Table.Walk.AmbientOrdinary25
universe u v
variable {k : Type u} [Field k] {A : Type v} {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)

/-- Fixed-frame comparison from the actual ordinary classes, not an assumed
identification of an abstract P.groups. -/
def framedOrdinaryHHClass25 (p : ℤ) : ordinaryHHQuot25 (Table.single U) p → D.bar.HH p :=
  Quot.lift (fun a : ordinaryClosedAt25 (Table.single U) p =>
    D.bar.cls p (toBar N (ordinaryToWalkCycle a.val a.property)))
    (fun a b h => (originalSoloOrdinary_quotient_iff_primitive25 N p a.val b.val
      a.property b.property).mpr h)

theorem framedOrdinaryHHClass_bij25 (p : ℤ) : Function.Bijective (framedOrdinaryHHClass25 N p) := by
  constructor
  · intro x y
    refine Quot.inductionOn x ?_
    intro a
    refine Quot.inductionOn y ?_
    intro b e
    exact Quot.sound ((originalSoloOrdinary_quotient_iff_primitive25 N p a.val b.val
      a.property b.property).mp e)
  · intro x
    obtain ⟨z,hz⟩ := D.bar.cls_surjective p x
    obtain ⟨P,hP,e⟩ := actualCycle_from_ordinary25 (toWalk N z)
    refine ⟨Quot.mk _ ⟨P,hP⟩,?_⟩
    change D.bar.cls p (toBar N (ordinaryToWalkCycle P hP)) = x
    rw [e]
    exact (congrArg (D.bar.cls p) ((cycles N p).right_inv z)).trans hz

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open PointRecovery PointRecovery.Morita Table.Walk Table.Walk.AmbientOrdinary25
open DiagonalBar.Paint
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {T : Finset I} {b : I → P k I} (C : Chart T b)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

/-- The concrete §4.3 formula uniquely determines the whole cochain.  Here I_n
is the actual strict dg isomorphism between the ordinary matrix coordinate
and the Hom at K, not a quasi-inverse supplied on cohomology. -/
theorem wholeInOrdinaryPull_iff_originalMatrixFormula25 (r : ℤ)
    (P : Product C.geometry.dg r) (Q : Product (Table.single (ordinaryAlgebra b)) r) :
    Q = actualOrdinaryFullPull25 C.whole_total P ↔
      ∀ {x y : Unit} {n : ℤ} (w : Table.Walk (Table.single (ordinaryAlgebra b)) x y)
        (h : w.deg+r=n), C.wholeIn.push x y n (terms Q w h) =
          terms P (w.map C.wholeIn) (n:=n) (by rw [Table.Walk.deg_map,h]) := by
  constructor
  · rintro rfl x y n w e
    exact actualOrdinaryFullPull_read25 C.whole_total P w e
  · intro h
    apply (originalLayoutTermsEquiv25 (Table.single (ordinaryAlgebra b)) r).injective
    apply Subtype.ext
    funext x y n w e
    change terms Q w e = terms (actualOrdinaryFullPull25 C.whole_total P) w e
    apply (C.whole_total x y n).injective
    exact (h w e).trans (actualOrdinaryFullPull_read25 C.whole_total P w e).symm

/- This hypothesis is §4.6(b,c), only on the concretely defined ordinary
wholeIn restriction, and not on the thus-far unrelated physical class map. -/
variable (K : ∀ p : ℤ, Function.Bijective (ordinaryHHPull25 C.whole_total p))

def wholeInPublishedCoordinates25 (p : ℤ) :
    ordinaryHHQuot25 C.geometry.dg p ≃ (fullSource b).bar.HH p :=
  (Equiv.ofBijective _ (K p)).trans
    (Equiv.ofBijective _ (Signed.framedOrdinaryHHClass_bij25 (fullFrame b) p))

theorem wholeInPublishedCoordinates_mk25 (p : ℤ) (a : ordinaryClosedAt25 C.geometry.dg p) :
    C.wholeInPublishedCoordinates25 K p (Quot.mk _ a) = (fullSource b).bar.cls p
      (Signed.toBar (fullFrame b) (Cycle.restrict C.whole_total (ordinaryToWalkCycle a.val a.property))) := by
  change (fullSource b).bar.cls p (Signed.toBar (fullFrame b)
    (ordinaryToWalkCycle _ (actualOrdinaryFullPull_closed25 C.whole_total a.val a.property))) = _
  rw [actualOrdinaryFullPull_cycle25]

/-- The literal local Atlas. Representatives are ALL actual ambient ordinary
cycles, not cycles at the generator; a class is labelled by its verified
generator coordinates. Its jet is evaluated on the original ambient word. -/
def wholeInPublishedAtlas25 : Atlas.{u,v,(max u v)+1} C where
  groups := (Signed.originalSoloBarModel25 (fullFrame b)).groups
  Rep := ordinaryClosedAt25 C.geometry.dg (-1)
  classOf a := ⟨C.wholeInPublishedCoordinates25 K (-1) (Quot.mk _ a)⟩
  onto := by
    intro z
    obtain ⟨x,hx⟩ := (C.wholeInPublishedCoordinates25 K (-1)).surjective z.down
    revert hx
    refine Quot.inductionOn x ?_
    intro a hx
    refine ⟨a,?_⟩
    apply ULift.ext
    exact hx
  jet a := (ordinaryToWalkCycle a.val a.property).jet
  coboundary a d h i := by
    have e : (Quot.mk _ a : ordinaryHHQuot25 C.geometry.dg (-1)) = Quot.mk _ d :=
      (C.wholeInPublishedCoordinates25 K (-1)).injective (congrArg ULift.down h)
    exact (DiagonalClasses.cls_eq _ _).mp (congrArg (ordinaryHHZeroHead25 C.geometry.dg i) e)

/-- Forget only the ULift in the existing solo model. Bracket is the genuine
one of the physical bar, and its unit identification is the existing matrix_one. -/
private def wholeInPublishedRun25 (b : I → P k I) :
    Hoch.Transfer (Signed.originalSoloBarModel25 (fullFrame b)).groups (fullValues b) where
  run _ := {toFun := ULift.down,map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl}
  one := matrix_one b
  bracket _ _ _ _ := rfl

/-- This is the actual point field of Chart.KellerData, with ALL of rep,
induces, empty, strict and bij supplied.  The assumption is only the named
external theorem on j* between ordinary products, not any of these fields. -/
def wholeInPublishedPoint25 : FullRestriction C (C.wholeInPublishedAtlas25 K) where
  run := wholeInPublishedRun25 b
  rep a := MonoObject.symbolAt (fullFrame b)
    (Cycle.restrict C.whole_total (ordinaryToWalkCycle a.val a.property))
  induces a := (C.wholeInPublishedCoordinates_mk25 K (-1) a).trans
    (congrArg ((fullSource b).bar.cls (-1)) (Signed.same_symbol (fullFrame b) _))
  empty a := by
    let c := ordinaryToWalkCycle a.val a.property
    apply Subtype.ext
    rw [← C.ordinary_empty,MonoObject.symbolAt_eq]
    exact (Cycle.restrict_output C.whole_total c () [] PUnit.unit).trans (c.empty C.Kpoint)
  strict z := by
    obtain ⟨P,hP,e⟩ := actualCycle_from_ordinary25 (Cycle.fromCenter z)
    refine ⟨⟨P,hP⟩,?_,?_⟩
    · change (ordinaryToWalkCycle P hP).jet.z = z.z
      rw [e,Cycle.central_head]
    · change (fullSource b).bar.Strict
        (MonoObject.symbolAt (fullFrame b) (Cycle.restrict C.whole_total (ordinaryToWalkCycle P hP)))
      rw [e]
      apply (fullFrame b).strict_Taylor
      intro d ne a
      apply (C.whole_full _).injective
      rw [map_zero,MonoObject.symbolAt_eq]
      exact (Cycle.restrict_output C.whole_total (Cycle.fromCenter z) () d a).trans
        (Cycle.central_positive z C.Kpoint d ne _)
  bij _ _ p := by
    constructor
    · intro a b h
      apply ULift.ext
      exact h
    · intro z
      exact ⟨ULift.up z,rfl⟩

#print axioms wholeInOrdinaryPull_iff_originalMatrixFormula25
#print axioms wholeInPublishedCoordinates_mk25
#print axioms wholeInPublishedPoint25
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
