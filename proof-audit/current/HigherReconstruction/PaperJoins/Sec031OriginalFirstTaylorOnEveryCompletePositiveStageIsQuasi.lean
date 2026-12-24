import HigherReconstruction.PaperJoins.Sec031OriginalPositiveCompletedOddTaylorFixedTailAndUnitForAllRates
import HigherReconstruction.PaperJoins.Sec031OriginalMovedHKRReturnsFromAllSingletonPhysicalQTwo
import HigherReconstruction.DiagonalNormalAtomDetect
import HigherReconstruction.OddRoofDRSelected
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.HHBarMap
open HigherReconstruction.DiagonalTower (Cochain Chain Quasi)
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
universe u
variable {K : Type u} [Field K] [LinearOrder K]
set_option maxHeartbeats 900000

/-- Unary closedness follows directly from the already verified all-words
physical cycle, even before the all-positive-arity CF law is available.
It is extended to the *completed* source with the correct filtration. -/
theorem genuine_odd_first_is_closed_on_every_completed_positive_input31
    (A:Star.Analytic K k) (o:Weight.Labels I) (P:Palette k I)
    {W:ℕ} (hw:1<W) (p:ℤ) (x:LP k I) (hx:x∈Weight.Pos k I W p) :
    dAt P .fixed p (originalSignedArityLift31 P 1 (((Cubic.selected A o P).flow hw).first p x))=0 := by
  let C:=Cubic.selected A o P
  let T:=C.flow hw
  let F:=originalSignedArityLift31 P 1
  let G:=fun y:LP k I=>dAt P .fixed p (F (T.first p y))
  apply Cut.vanishes_on_keys P W .fixed p (p+1) G hw _ _ _ x hx
  · intro y z hy hz
    change dAt P .fixed p (F (T.first p (y+z)))= dAt P .fixed p (F (T.first p y))+
        dAt P .fixed p (F (T.first p z))
    rw [Grid.first_add T p y z hy hz,map_add,map_add]
  · intro r y hr hy
    exact tail_d P (originalSignedArityLiftTakesEachEvenTailToFixedTail31 P 1 (W:ℤ) r p _
      (T.first_weight hr hy))
  · intro j t eq good
    subst p
    have h0 : T.first (Grid.deg j) (Cut.keyAtom j (1:k))=C.map [j] :=
      Grid.recover_one hw (C.certified W) good
    have h1 : F (C.map [j])=Unsuspend.move (wt true P.g) (physicalOddCF31 A o P [j]) :=
      (congrArg F (TaylorAt_positive A o P [j] (by simp)).symm).trans
         (originalSignedLiftOnActualSelectedBasis31 A o P [j])
    have h2 := (genuine_original_closed_HKR_and_specified_even_fibre31 A o P j).2.1
    have d : Grid.index [j]=Grid.deg j := by simp [Grid.index]
    change dAt P .fixed (Grid.index [j]) (Unsuspend.move (wt true P.g) (physicalOddCF31 A o P [j]))=0 at h2
    rw [d] at h2
    change dAt P .fixed (Grid.deg j) (F (T.first _ (Cut.keyAtom j t)))=0
    rw [Grid.key_scale j t,Grid.first_scale T _ t _ (Cut.keyAtom_mem W j (1:k) rfl good),
      map_smul,map_smul]
    change t • dAt P .fixed (Grid.deg j) (F (T.first (Grid.deg j) (Cut.keyAtom j (1:k)))) = 0
    rw [h0,h1,h2,smul_zero]

omit [CharZero k] in
/-- For a fixed triangle of chain maps U, rho, E with rho U=E,
injectivity of H(rho) and the verified quasi-isomorphism E imply U is a quasi-isomorphism.
No surjectivity of rho on cochains (and no inverse cochain map) is needed. -/
private theorem original_quasi_via_injective_comparison31 {D E H:Cochain k}
    (f:Chain D E) (q:Chain E H) (h:Chain D H) (qh:Quasi h) (qq:Quasi q)
    (cmp:∀p x,q.app p (f.app p x)=h.app p x) : Quasi f := by
  constructor
  · intro p y hy
    obtain ⟨x,hx,w,hw⟩:=qh.lift p (q.app (p+1) y) (by rw [q.comm,hy,map_zero])
    have closed : E.d (p+1) (y-f.app (p+1) x)=0 := by rw [map_sub,hy,f.comm,hx,map_zero,sub_zero]
    have d : H.d p w=q.app (p+1) (y-f.app (p+1) x) := by
      rw [map_sub,cmp,←hw]
      abel
    obtain ⟨z,hz⟩:=qq.detect p (y-f.app (p+1) x) closed ⟨w,d⟩
    exact ⟨x,hx,z,by rw [hz];abel⟩
  · rintro p x hx ⟨w,hw⟩
    exact qh.detect p x hx ⟨q.app p w,by rw [q.comm,hw,cmp]⟩

def genuineOriginalFixedFirstOnTail31 {P:Palette k I} {W:ℕ} (T:Series P W)
    {r:ℤ} (hr:1≤r) (p:ℤ) :
    (Stage.source k I W r).X p →ₗ[k] (Stage.target P .fixed (W:ℤ) r).X p where
  toFun x := ⟨originalSignedArityLift31 P 1 (T.first (p+1) x.val),
    originalSignedArityLiftTakesEachEvenTailToFixedTail31 P 1 (W:ℤ) r (p+1) _
      (T.first_weight hr x.property)⟩
  map_add' x y:=Subtype.ext ((congrArg (originalSignedArityLift31 P 1)
    (Grid.first_add T (p+1) x.val y.val (Weight.space_mono hr x.property)
      (Weight.space_mono hr y.property))).trans (map_add _ _ _))
  map_smul' c x:=Subtype.ext ((congrArg (originalSignedArityLift31 P 1)
    (Grid.first_scale T (p+1) c x.val (Weight.space_mono hr x.property))).trans (map_smul _ _ _))

def genuineOriginalFixedFirstChain31
    (A:Star.Analytic K k) (o:Weight.Labels I) (P:Palette k I) {W:ℕ} (hw:1<W) {r:ℤ} (hr:1≤r) :
    Chain (Stage.source k I W r) (Stage.target P .fixed (W:ℤ) r) where
  app := genuineOriginalFixedFirstOnTail31 ((Cubic.selected A o P).flow hw) hr
  comm p x:= by
    change _=genuineOriginalFixedFirstOnTail31 ((Cubic.selected A o P).flow hw) hr (p+1) 0
    rw [map_zero]
    apply Subtype.ext
    exact genuine_odd_first_is_closed_on_every_completed_positive_input31 A o P hw (p+1) x.val
      (Weight.space_mono hr x.property)

/-- On EVERY actual filtration stage, the unary coefficient of our particular
completed odd extension is a quasi-isomorphism both to the fixed subcomplex
and, by literal inclusion of the SAME cochain, to the full odd complex. -/
theorem genuine_original_odd_first_on_every_filtration_stage_is_quasi31
    (A:Star.Analytic K k) (o:Weight.Labels I) (P:Palette k I) {W:ℕ} (hw:1<W) {r:ℤ} (hr:1≤r) :
    let f:=genuineOriginalFixedFirstChain31 A o P hw hr
    Quasi f ∧ Quasi ((Stage.strict (fixed_every_tail P (W:ℤ) r)).comp f) := by
  let f:=genuineOriginalFixedFirstChain31 A o P hw hr
  obtain ⟨h,qh,val⟩:= Stage.Shift.selected_signed A o P hw hr
  have actual (p:ℤ) (x:(Stage.source k I W r).X p) :
      restrict P (f.app p x).val=(h.app p x).val := by
    change restrict P (originalSignedArityLift31 P 1
      (((Cubic.selected A o P).flow hw).first (p+1) x.val))=(h.app p x).val
    rw [originalSignedArityLiftRestrictsToInput31]
    exact (val p x).1.symm
  constructor
  · exact original_quasi_via_injective_comparison31 f (Stage.strict (literal_every_tail P (W:ℤ) r)) h qh
      (Stage.restriction_quasi P (W:ℤ) r) (fun p x=>Subtype.ext (actual p x))
  · exact original_quasi_via_injective_comparison31 ((Stage.strict (fixed_every_tail P (W:ℤ) r)).comp f)
      (Stage.strict (projection_every_tail P (W:ℤ) r)) h qh
      (Stage.strict_quasi (projection_every_tail P (W:ℤ) r)) (fun p x=>Subtype.ext (actual p x))

#print axioms genuine_odd_first_is_closed_on_every_completed_positive_input31
#print axioms genuine_original_odd_first_on_every_filtration_stage_is_quasi31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
