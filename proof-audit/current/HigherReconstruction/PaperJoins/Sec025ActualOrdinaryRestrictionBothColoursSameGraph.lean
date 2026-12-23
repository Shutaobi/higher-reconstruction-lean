import HigherReconstruction.DiagonalPaintKeller
import HigherReconstruction.PaperJoins.Sec025ActualSoloBarUnsignedGroupsSignedLie
import HigherReconstruction.PaperJoins.Sec025ActualSoloOrdinaryAllDegreePrimitive

/-! Actual ordinary restriction along a full dg inclusion. It is characterized
on the unsuspended inputs, before using sign translation. At the end the
two original colours of ONE attached graph are read in the same marked frame. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.AmbientOrdinary25
open DiagonalWeights
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} {F : L.Embedding M} {r n : ℤ}
  {x y : S}

private theorem degreesOfMap25 (F : L.Embedding M) (w : Walk L x y) :
    degrees (w.map F) = degrees w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [Walk.map_cons,degrees_cons,degrees_cons,ih]

private theorem fullPullTermsLinear25 (q : Walk.Total F) (P : Product M r) :
    Walk.Multilinear (Walk.pull q (terms P)) :=
  Walk.Fits.linear (A:=F) (f:=Walk.pull q (terms P)) (g:=terms P)
    (fun {_ _ _} u h => Walk.pull_fits q (terms P) u h) q (terms_linear P)

/-- The ordinary restriction: push each argument along F and pull the output
back through the isomorphism on the SAME source and target Hom. -/
def actualOrdinaryFullPull25 (q : Walk.Total F) (P : Product M r) : Product L r :=
  productOfTerms25 (Walk.pull q (terms P)) (fullPullTermsLinear25 q P)

theorem actualOrdinaryFullPull_read25 (q : Walk.Total F) (P : Product M r) :
    Walk.Fits F (terms (actualOrdinaryFullPull25 q P)) (terms P) := by
  intro x y n w h
  exact (congrArg (fun z : (L.hom x y).X n => F.push x y n z)
    (productOfTerms_read25 (Walk.pull q (terms P)) (fullPullTermsLinear25 q P) w h)).trans
      (Walk.pull_fits q (terms P) w h)

private theorem signedFits25 {a : Walk.TermsAt L r} {b : Walk.TermsAt M r}
    (e : Walk.Fits F a b) : Walk.Fits F (translate a) (translate b) := by
  intro x y n w h
  change F.push x y n (twist (signExp r (degrees w)) (a w h)) =
    twist (signExp r (degrees (w.map F))) (b (w.map F) _)
  rw [degreesOfMap25,twist_map,e w h]

/-- Full cochain map, not only a restriction on classes or on closed inputs. -/
theorem actualOrdinaryFullPull_differential25 (q : Walk.Total F) (P : Product M r)
    (w : Walk L x y) (h : w.deg+r=n) :
    F.push x y (n+1) (ordinaryDifferential (terms (actualOrdinaryFullPull25 q P)) w h) =
      ordinaryDifferential (terms P) (w.map F) (by rw [Walk.deg_map,h]) := by
  have e : Walk.Fits F (translate (terms (actualOrdinaryFullPull25 q P)))
      (translate (terms P)) := by
    intro x' y' n' v hv
    exact signedFits25 (actualOrdinaryFullPull_read25 q P) v hv
  have inj : Function.Injective (fun a : (M.hom (F.obj x) (F.obj y)).X (n+1) =>
      twist (signExp (r+1) (degrees w)) a) := by
    intro a b ab
    by_cases z : signExp (r+1) (degrees w)%2=0 <;> simpa [twist,z] using ab
  apply inj
  change twist (signExp (r+1) (degrees w))
      (F.push x y (n+1) (ordinaryDifferential (terms (actualOrdinaryFullPull25 q P)) w h)) =
    twist (signExp (r+1) (degrees w)) (ordinaryDifferential (terms P) (w.map F) _)
  rw [← twist_map (F.push x y (n+1)),
    ordinaryDifferential_to_actual_rhs (terms (actualOrdinaryFullPull25 q P)) w h,map_sub,
    Walk.deriv_map,e w h,Walk.Fits.map_rhs (A:=F) (f:=translate (terms (actualOrdinaryFullPull25 q P)))
      (g:=translate (terms P)) (fun {_ _ _} v hv => e v hv) w _]
  simpa only [degreesOfMap25] using
    (ordinaryDifferential_to_actual_rhs (terms P) (w.map F) (n:=n) (by rw [Walk.deg_map,h])).symm

theorem actualOrdinaryFullPull_closed25 (q : Walk.Total F) (P : Product M r) (hp : OrdinaryClosed P) :
    OrdinaryClosed (actualOrdinaryFullPull25 q P) := by
  intro x y n w h
  apply (q x y (n+1)).injective
  rw [map_zero,actualOrdinaryFullPull_differential25]
  exact hp _ _

private theorem sameCycle25 {a b : Walk.Cycle L r} (e : Eq (α:=Walk.TermsAt L r) a.terms b.terms) :
    a=b := by
  let V := {f : Walk.TermsAt L r // Walk.Multilinear f ∧ Walk.Closed f}
  let mk (z : V) : Walk.Cycle L r := ⟨z.val,z.property.1,z.property.2⟩
  exact congrArg mk (show (⟨a.terms,a.linear,a.cycle⟩ : V) = ⟨b.terms,b.linear,b.cycle⟩ from Subtype.ext e)

theorem actualOrdinaryFullPull_cycle25 (q : Walk.Total F) (P : Product M r) (hp : OrdinaryClosed P) :
    ordinaryToWalkCycle _ (actualOrdinaryFullPull_closed25 q P hp) =
      Walk.Cycle.restrict q (ordinaryToWalkCycle P hp) := by
  apply sameCycle25
  funext x y n w h
  apply (q x y n).injective
  exact (signedFits25 (actualOrdinaryFullPull_read25 q P) w h).trans
    (Walk.Cycle.restrict_eq q (ordinaryToWalkCycle P hp) w h).symm
end HigherReconstruction.PointRecovery.Morita.Table.Walk.AmbientOrdinary25

namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open PointRecovery.Morita PointRecovery.Morita.Table Table.Walk Table.Walk.AmbientOrdinary25
universe u v w
variable {k : Type u} [Field k] {A : Type v} {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
  {T : Type w} {M : Table.{u,max u v,w} k T} {F : (Table.single U).Embedding M}

theorem actualSoloFullPull_class25 (q : Total F) (p : ℤ)
    (P : Product M (p+1)) (hP : OrdinaryClosed P) :
    Graded.side N (originalSoloBarGraded25 N) p
      ((originalSoloBarGraded25 N).classOf p
        (ordinaryToWalkCycle _ (actualOrdinaryFullPull_closed25 q P hP))) =
      D.bar.cls p (toBar N (Cycle.restrict q (ordinaryToWalkCycle P hP))) := by
  rw [Graded.side_cls,actualOrdinaryFullPull_cycle25]

/-- A primitive on the graph, not a new primitive at its endpoint. -/
theorem actualSoloFullPull_of_ambient_primitive25 (q : Total F) (p : ℤ)
    (P Q : Product M (p+1)) (hP : OrdinaryClosed P) (hQ : OrdinaryClosed Q)
    (V : Product M p) (hv : ∀ {x y : T} {n : ℤ} (w : Walk M x y) (h : w.deg+p=n),
      terms P w (n:=n+1) (by omega) - terms Q w (n:=n+1) (by omega) =
        ordinaryDifferential (terms V) w h) :
    D.bar.cls p (toBar N (Cycle.restrict q (ordinaryToWalkCycle P hP))) =
      D.bar.cls p (toBar N (Cycle.restrict q (ordinaryToWalkCycle Q hQ))) := by
  rw [← actualOrdinaryFullPull_cycle25 q P hP,←actualOrdinaryFullPull_cycle25 q Q hQ]
  apply (originalSoloOrdinary_quotient_iff_primitive25 N p _ _ _ _).mpr
  refine ⟨actualOrdinaryFullPull25 q V,?_⟩
  intro x y n w h
  apply (q x y (n+1)).injective
  rw [map_sub,actualOrdinaryFullPull_read25 q P w,actualOrdinaryFullPull_read25 q Q w,
    actualOrdinaryFullPull_differential25]
  exact hv (w.map F) (by rw [Walk.deg_map,h])

#print axioms actualSoloFullPull_class25
#print axioms actualSoloFullPull_of_ambient_primitive25
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed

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
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {T : Finset I} {b : I → P k I} (C : Chart T b) (W : Potential k T)
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
local notation "pairD" => (AdaptedPair.two (deform C.ad W.order W.weight))

/-- The diagonal Hom of either colour uses the actual untwisted chain isomorphism
even for the nonzero twist. Nothing of the sort is claimed for a mixed Hom. -/
private def physicalColorHom25 (i : Bool) :
    Morphism (RingHom.id k) (algebra C.ad) (Table.atLabel pairD i) where
  f := C.colorAt W i
  one := by cases i <;> rfl
  mul _ _ _ := by cases i <;> rfl

private theorem physicalColorCover25 (i : Bool) : Cover (C.physicalColorHom25 W i).f where
  onto _ x := ⟨x,rfl⟩
  acyclic _ _ _ hx := ⟨0,by rw [map_zero,map_zero]; exact ⟨hx.symm,rfl⟩⟩

def originalPhysicalColorIn25 (i : Bool) :
    (Table.single (algebra C.ad)).Embedding pairD :=
  Table.Embedding.singleAt i (algebra C.ad) (C.physicalColorHom25 W i)
    (C.physicalColorCover25 W i).quasi

theorem originalPhysicalColorTotal25 (i : Bool) : Total (C.originalPhysicalColorIn25 W i) :=
  fun _ _ _ => ⟨fun _ _ e => e,fun x => ⟨x,rfl⟩⟩

/-- Both ordinary restrictions from the SAME attached graph actually have the
marked coderivation classes of its ONE painted cocycle. In particular the
true-colour statement is not a new choice of an HH⁰ representative. -/
theorem originalKandTwistSameGraphClass25 (P : Product (C.attached W).dg 0)
    (hp : OrdinaryClosed P) (i : Bool) :
    let q := Hoch.left_total (C.supportedPair C.supported W)
    let P₂ := actualOrdinaryFullPull25 q P
    let hp₂ : OrdinaryClosed P₂ := by
      intro x y n v h
      exact actualOrdinaryFullPull_closed25 q P hp v h
    let c₂ := Cycle.restrict q (ordinaryToWalkCycle P hp)
    Signed.Graded.side (frame C.ad) (Signed.originalSoloBarGraded25 (frame C.ad)) (-1)
      ((Signed.originalSoloBarModel25 (frame C.ad)).cls
        (ordinaryToWalkCycle _ (actualOrdinaryFullPull_closed25 (C.originalPhysicalColorTotal25 W i) P₂ hp₂))) =
        (source C.ad).bar.cls (-1) (((C.paints W).cocycle c₂).atObj i) := by
  let q := Hoch.left_total (C.supportedPair C.supported W)
  have h₂ : OrdinaryClosed (actualOrdinaryFullPull25 q P) := by
    intro x y n v h
    exact actualOrdinaryFullPull_closed25 q P hp v h
  dsimp only
  rw [Signed.Graded.side_zero,
    actualOrdinaryFullPull_cycle25 (C.originalPhysicalColorTotal25 W i) (actualOrdinaryFullPull25 q P) h₂,
    actualOrdinaryFullPull_cycle25 q P hp]
  apply congrArg ((source C.ad).bar.cls (-1))
  apply (frame C.ad).Taylor_inj
  rw [MonoObject.symbolAt_eq]
  let c₂ := Cycle.restrict (Hoch.left_total (C.supportedPair C.supported W)) (ordinaryToWalkCycle P hp)
  have a := Cycle.restrict_output (C.originalPhysicalColorTotal25 W i) c₂ ()
  have b := C.pairAlong W c₂ i
  exact Terms.Along.unique (f:=C.colorAt W i) a b (fun _ _ _ h => h)

#print axioms originalKandTwistSameGraphClass25
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
