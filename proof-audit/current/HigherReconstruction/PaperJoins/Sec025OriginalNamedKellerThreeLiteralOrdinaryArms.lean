import HigherReconstruction.PaperJoins.Sec025OriginalSmallPublishedGraphComposites
import HigherReconstruction.DiagonalWalkKellerOrdinaryInputs31

/-! Relate the TWO real HH presentations on the identical unrestricted product:
the ordinary generators of the local chart, and the published-Keller input via
the actual enriched Walk complex. The proof uses the primitive at any object
layout, including the empty one. No quasi-isomorphism or rank is postulated. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.AmbientOrdinary25
open DiagonalWeights DiagonalClasses
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {F : L.Embedding M}

private theorem coeffTwistSub25 {V : Type*} [AddCommGroup V] (l : ℤ) (a b : V) :
    twist l (a-b) = twist l a - twist l b := by
  unfold twist
  split <;> abel

private theorem coeffTwistInj25 {V : Type*} [AddCommGroup V] (l : ℤ) :
    Function.Injective (fun z : V => twist l z) := by
  intro a b h
  by_cases t : l%2=0 <;> simpa [twist,t] using h

private theorem originalAmbientQuotKernel25 (p : ℤ) (a b : ordinaryClosedAt25 L p) :
    actualWalkClass31 (ordinaryToWalkCycle a.val a.property) =
        actualWalkClass31 (ordinaryToWalkCycle b.val b.property) ↔
      ordinaryDifferencePrimitive25 p a b := by
  rw [actualWalkClass31_eq_iff (r:=p)]
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨signedProductOfTerms25 (L:=L) (r:=p) f hf,?_⟩
    intro x y n w h
    apply coeffTwistInj25 (signExp (p+1) (degrees w))
    exact (coeffTwistSub25 _ _ _).trans
      ((he w h).trans (signedProduct_differential25 (L:=L) (r:=p) f hf w h).symm)
  · rintro ⟨v,hv⟩
    refine ⟨translate (L:=L) (r:=p) (terms v),?_,?_⟩
    · intro x y z d j n l u h
      exact translate_linear (L:=L) (r:=p) (f:=terms v) (terms_linear v)
        (x:=x) (y:=y) (z:=z) (d:=d) (p:=j) (n:=n) l u h
    · intro x y n w h
      change twist (signExp (p+1) (degrees w)) (terms a.val w _) -
        twist (signExp (p+1) (degrees w)) (terms b.val w _) = _
      rw [← coeffTwistSub25,hv w h]
      exact ordinaryDifferential_to_actual_rhs (terms v) w h

def originalGraphActualHHClass25 (L : Table.{u,max u v,w} k S) (p : ℤ) :
    ordinaryHHQuot25 L p → H (actualWalkHochschild31 L) (p+1) :=
  Quot.lift (fun a : ordinaryClosedAt25 L p => actualWalkClass31 (ordinaryToWalkCycle a.val a.property))
    (fun a b ab => (originalAmbientQuotKernel25 p a b).mpr ab)

theorem originalGraphActualHHClass_bij25 (L : Table.{u,max u v,w} k S) (p : ℤ) :
    Function.Bijective (originalGraphActualHHClass25 L p) := by
  constructor
  · intro x y
    refine Quot.inductionOn x ?_
    intro a
    refine Quot.inductionOn y ?_
    intro b e
    exact Quot.sound ((originalAmbientQuotKernel25 p a b).mp e)
  · intro y
    obtain ⟨c,hc⟩ := actualWalkClass31_surjective (L:=L) (r:=p+1) y
    obtain ⟨P,hP,e⟩ := actualCycle_from_ordinary25 c
    refine ⟨Quot.mk _ ⟨P,hP⟩,?_⟩
    exact (congrArg (actualWalkClass31 (L:=L) (r:=p+1)) e).trans hc

theorem originalGraphActualHHClass_pull25 (q : Total F) (p : ℤ) (a : ordinaryHHQuot25 M p) :
    originalGraphActualHHClass25 L p (ordinaryHHPull25 q p a) =
      actualWalkPullH31 q (p+1) (originalGraphActualHHClass25 M p a) := by
  refine Quot.inductionOn a ?_
  intro b
  change actualWalkClass31 (ordinaryToWalkCycle _ (actualOrdinaryFullPull_closed25 q b.val b.property)) =
    actualWalkPullH31 q (p+1) (actualWalkClass31 (ordinaryToWalkCycle b.val b.property))
  rw [actualOrdinaryFullPull_cycle25,actualWalkPullH31_literal]

theorem originalGraphOrdinaryBij_of_actual25 (q : Total F) (p : ℤ)
    (hp : Function.Bijective (actualWalkPullH31 q (p+1))) :
    Function.Bijective (ordinaryHHPull25 q p) := by
  constructor
  · intro x y e
    apply (originalGraphActualHHClass_bij25 M p).1
    apply hp.1
    exact (originalGraphActualHHClass_pull25 q p x).symm.trans
      ((congrArg (originalGraphActualHHClass25 L p) e).trans (originalGraphActualHHClass_pull25 q p y))
  · intro y
    obtain ⟨z,hz⟩ := hp.2 (originalGraphActualHHClass25 L p y)
    obtain ⟨x,hx⟩ := (originalGraphActualHHClass_bij25 M p).2 z
    exact ⟨x,(originalGraphActualHHClass_bij25 L p).1 ((originalGraphActualHHClass_pull25 q p x).trans
      ((congrArg (actualWalkPullH31 q (p+1)) hx).trans hz))⟩

#print axioms originalGraphActualHHClass_bij25
#print axioms originalGraphActualHHClass_pull25
end HigherReconstruction.PointRecovery.Morita.Table.Walk.AmbientOrdinary25

namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk Table.Walk.AmbientOrdinary25
universe u v w t
variable {k : Type u} [Field k]

private theorem originalRightGraphLegFromKernel25
    {C : Category.{u,max u v,w} k} {D : Category.{u,max u v,t} k}
    (G : C.dg.Embedding D.dg) (h : LiteralKellerOrdinaryGraphRight31.{u,v,w,t} G) (p : ℤ) :
    Function.Bijective (ordinaryHHPull25 (right_total G) p) :=
  originalGraphOrdinaryBij_of_actual25 (L:=D.dg) (M:=Table.Graph.glue G)
    (F:=Table.Graph.right G) (right_total G) p
    (LiteralKellerOrdinaryGraphRight31.toActual (F:=G) h (p+1))

private theorem originalLeftGraphLegFromKernel25
    {C D : Category.{u,max u v,w} k} (G : C.dg.Embedding D.dg) (E : QuasiEquivalence C D)
    (eqG : E.toEmbedding = G) (h : LiteralKellerOrdinaryGraphLeft31 E) (p : ℤ) :
    Function.Bijective (ordinaryHHPull25 (left_total G) p) := by
  subst G
  exact originalGraphOrdinaryBij_of_actual25 (L:=C.dg) (M:=Table.Graph.glue E.toEmbedding)
    (F:=Table.Graph.left E.toEmbedding) (left_total E.toEmbedding) p
    (LiteralKellerOrdinaryGraphLeft31.toActual (F:=E) h (p+1))

end HigherReconstruction.PointRecovery.Morita.Hoch

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open PointRecovery PointRecovery.Morita Table.Graph Table.Walk Table.Walk.AmbientOrdinary25
open DiagonalBar.Paint
universe u v
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I] [CharZero k]
  {T : Finset I} {b : I → P k I} (C : Chart T b)

/-- All three ordinary restrictions actually used by the local Keller square,
from the two named published graph inputs. No full-faithfulness required of
an extra functor, and no left-leg density assertion on the large graph. -/
theorem originalNamedKellerArms_onChosenTwist25 (W : Potential k T)
    (Js : Hoch.OrdinaryKellerGraphLaw31.{u,v,0} k)
    (Ja : Hoch.LiteralKellerOrdinaryAcrossRight31.{u,v,(max u v)+1} k) (p : ℤ) :
    Function.Bijective (ordinaryHHPull25 (Hoch.left_total C.smallArrow) p) ∧
    Function.Bijective (ordinaryHHPull25 (Hoch.right_total C.smallArrow) p) ∧
    Function.Bijective (ordinaryHHPull25 (Hoch.right_total (C.supportedPair C.supported W)) p) := by
  let A : PointRecovery.Morita.Category.{u,max u v,0} k := Hoch.solo (algebra C.ad)
  let B : PointRecovery.Morita.Category.{u,max u v,0} k := Hoch.solo (ordinaryAlgebra b)
  let f : A.dg.Embedding B.dg := C.smallArrow
  let e : QuasiEquivalence A B := C.smallEquivalence
  let g : (C.pairTable W).dg.Embedding C.geometry.dg := C.supportedPair C.supported W
  exact ⟨Hoch.originalLeftGraphLegFromKernel25 (C:=A) (D:=B) f e rfl (Js.left e) p,
    Hoch.originalRightGraphLegFromKernel25 (C:=A) (D:=B) f (Js.right (C:=A) (D:=B) f) p,
    Hoch.originalRightGraphLegFromKernel25 (C:=C.pairTable W) (D:=C.geometry) g
      (Ja (C:=C.pairTable W) (D:=C.geometry) g) p⟩

#print axioms originalNamedKellerArms_onChosenTwist25
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
