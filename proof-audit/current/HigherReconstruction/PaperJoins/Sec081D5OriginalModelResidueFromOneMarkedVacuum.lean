import HigherReconstruction.DiagonalBRTVRegular
import HigherReconstruction.DiagonalSelectedTwMarkedSupport
import HigherReconstruction.MXRep
import HigherReconstruction.DiagonalEnhancementScalar
import HigherReconstruction.DiagonalTargetCreation

/-! Transport the actual coordinate homotopies through the two marks in one
original MF table.  No scalar linearity is asked of an arbitrary equivalence
of singularity categories.  The point comparison used is only (2.19) for
the supplied splitting of this very F. -/
noncomputable section
set_option autoImplicit false

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart
open Characteristic.K.HExt.Polar Periodic PointRecovery PointRecovery.Morita
open FormalDiagonalHessian FormalDiagonalSubstitution
open CompletedDiagonalOperators CompletedDiagonalSpecialization CompletedDiagonalFormal
open DiagonalOrdinary DiagonalMixed DiagonalExterior
open DiagonalRight DiagonalCurved DiagonalRect DiagonalTower DiagonalWeights
open DiagonalEnriched DiagonalClasses
open DiagonalPowerBoxes MvPowerSeries
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 190000

variable {I k R₀ : Type} [Field k] [CommRing R₀] [Algebra k R₀]
  [DecidableEq I] [Fintype I] [IsLocalRing R₀]
  {E : Equation k I R₀} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R₀ N] [Module.Finite R₀ N], Y.O}
  (p : Models E Y Γ)

/-- Both labels are matched in the *original* finite MF table.  The exact
arrow in the premise is the vacuum-to-residue map on the actual cokernel,
not a freely chosen isomorphism between the probe and the residue object. -/
theorem originalKappaAssignedProbeMatch22
    {b : I → MvPowerSeries I k} (hb : Splits E.F b)
    (vac : p.singular.model.dg.Invertible
      (p.singular.coh.fromMap (M:=HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.cokernel (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ofEquiv E.coords) (point hb)) (N:=BRTV.Coh.residue R₀)
        (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.comparison (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ofEquiv E.coords) E.sing hb))) :
    Nonempty ((BRTV.free E.F).dg.Match (point hb) (p.probe (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀)))) := by
  let q := p.probe (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀))
  let a := BRTV.affine E.nz
  have closed := BRTV.Singularity.FullSource.closed E.sing
  let r : Route (BRTV.free E.F) Y.enhancement := p.orlov.route p.atResidue closed a
  have hp : r.carries (point hb) (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀)) :=
    ⟨_,p.matrix.raw_at closed (point hb),_,p.coker a (point hb),_,
      Route.identifies vac,p.atResidue.residue⟩
  let N : BRTV.Coh R₀ := p.literal (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀))
  have hq : r.carries q (Γ N.M) :=
    ⟨_,p.matrix.raw_at closed q,_,p.coker a q,_,⟨Table.Match.refl _ _⟩,p.module N⟩
  have target : Nonempty (Y.B.chain.table.Match (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀)) (Γ N.M)) :=
    Y.B.isomorphism (p.assigned (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀)))
  exact Route.reflects_pair r (a:=point hb) (b:=q) (c:=Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀))
    (d:=Γ N.M) hp hq target

/-- The actual P-linear degree -1 coordinate homotopies on the representative
*chosen by p* at Γ(R/m).  The only marked comparison is the natural PV map
for the displayed splitting; four-coordinate D₅ is its literal specialization. -/
theorem originalKappaAssignedProbeNullAt22
    {b : I → MvPowerSeries I k} (hb : Splits E.F b)
    (vac : p.singular.model.dg.Invertible
      (p.singular.coh.fromMap (M:=HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.cokernel (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ofEquiv E.coords) (point hb)) (N:=BRTV.Coh.residue R₀)
        (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.comparison (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ofEquiv E.coords) E.sing hb))) :
    NullAt (p.probe (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀))) := by
  let Q : (BRTV.free E.F).Obj → Prop := fun _ => True
  let x : Subtype Q := ⟨point hb,trivial⟩
  let y : Subtype Q := ⟨p.probe (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀)),trivial⟩
  let φ := algebraMap k (MvPowerSeries I k)
  obtain ⟨g⟩ := p.originalKappaAssignedProbeMatch22 hb vac
  let m : (framed φ Q).dg.Match x y := ⟨g.f,g.g,g.gf,g.fg⟩
  apply PointRecovery.Morita.nulls Q y
  intro i
  let z := PointRecovery.Morita.scalar φ Q (MvPowerSeries.X i)
  apply z.vanishes m
  let D := (framed φ Q).dg.hom x x
  let l := PointRecovery.kill hb i
  let w : D.X (-1) := ⟨l.H,by
    intro n t ht
    rw [← sub_eq_add_neg]
    exact l.degree n t ht⟩
  have dw : D.d (-1) w = (scalarCycle φ Q (MvPowerSeries.X i) x).val := by
    apply Subtype.ext
    apply LinearMap.ext
    intro t
    change ((Maps (point hb) (point hb)).d (-1) w).val t =
      (MvPowerSeries.X i : MvPowerSeries I k) • t
    refine (HigherReconstruction.DiagonalCurved.hom_apply (PointRecovery.point hb).obj
      (PointRecovery.point hb).obj (-1) w t).trans ?_
    change (PointRecovery.point hb).obj.D (l.H t) - (-(l.H ((PointRecovery.point hb).obj.D t))) = _
    exact (sub_neg_eq_add _ _).trans (l.eqn t)
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change (scalarCycle φ Q (MvPowerSeries.X i) x).val ∈ boundaries D 0
  have e := boundary_at (D:=D) (n:=-1)
  norm_num at e
  exact (e _).mpr ⟨w,dw⟩

#print axioms originalKappaAssignedProbeMatch22
#print axioms originalKappaAssignedProbeNullAt22
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end


/-! Descend a literal odd homotopy on the probe assigned to Γ(k).  The
middle free module is the odd folded row of that probe.  No comparison
with the ungraded cokernel of a different eight-by-eight matrix is used. -/
noncomputable section
set_option autoImplicit false
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open PointRecovery.Morita DiagonalRight DiagonalRect DiagonalCurved
open DiagonalWeights FormalDiagonalHessian
open FiniteQuotient.Recognition.Periodic
open HigherReconstruction.Periodic
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 11600
set_option synthInstance.maxHeartbeats 170000

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
  (h : Hyp S R) (V : Probe S (AddMonoidAlgebra.single 1 h.w))

/-- A homotopy of the scalar endomorphism factors that very scalar
through the other finite free row over the hypersurface. -/
theorem originalFoldHomotopyFreeIdentity22 (s : S) (l : Kills V.obj s) :
    letI := modR h V
    ∀ C : Support.Cover R (Fold.cok V), algebraMap S R s • C.identity = 0 := by
  letI := modR h V
  letI : IsScalarTower S R (Fold.cok V) :=
    IsScalarTower.of_algebraMap_smul (act_eq h (Fold.killed V))
  intro C
  let up : Periodic S := AddMonoidAlgebra.single (1 : ℤ) (1 : S)
  let dn : Periodic S := AddMonoidAlgebra.single (-1 : ℤ) (1 : S)
  have cancel : up * dn = 1 := by
    change (AddMonoidAlgebra.single (1 : ℤ) (1 : S) : Periodic S) *
      AddMonoidAlgebra.single (-1 : ℤ) (1 : S) = 1
    calc
      _ = (AddMonoidAlgebra.single (0 : ℤ) (1 : S) : Periodic S) := by
        rw [AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul]
      _ = 1 := rfl
  let h₁ : V.obj.part (-1) →ₗ[S] V.obj.part 0 :=
    (((up • l.H).restrictScalars S).domRestrict (V.obj.part (-1))).codRestrict _ (by
      intro x
      let v : V.obj.part (-2) := ⟨_,l.degree (-1) x.val x.property⟩
      exact Fold.periodic V (-2) 1 1 v)
  let q := (LinearMap.range (Fold.d₁ V)).mkQ
  have reduced (x : V.obj.part 0) : q (h₁ (Fold.d₀ V x)) = s • q x := by
    let h₀ : V.obj.part (-1) := ⟨_,l.degree 0 x.val x.property⟩
    have raw : Fold.d₁ V h₀ + h₁ (Fold.d₀ V x) = s • x := by
      apply Subtype.ext
      change V.obj.D (l.H x.val) + up • l.H (dn • V.obj.D x.val) = s • x.val
      rw [map_smul,smul_smul,cancel,one_smul]
      exact l.eqn _
    have killed : q (Fold.d₁ V h₀) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨h₀,rfl⟩
    calc q (h₁ (Fold.d₀ V x)) = q (Fold.d₁ V h₀ + h₁ (Fold.d₀ V x)) := by
             rw [map_add,killed,zero_add]
         _ = q (s • x) := congrArg q raw
         _ = s • q x := map_smul q s x
  let e₀ := coeffs h V 0
  let e₁ := coeffs h V (-1)
  let U := originalFrame h V
  let b := q.comp (h₁.comp e₁.symm.toLinearMap)
  obtain ⟨g,hg⟩ := h.down b
  have fact : g.comp U.dual.j = (algebraMap S R s) • (LinearMap.id : Module.End R (Fold.cok V)) := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := U.e.onto x
    change g (U.dual.j (U.e.p v)) = (algebraMap S R s) • U.e.p v
    rw [U.dual.jp,hg]
    change q (h₁ (e₁.symm (e₁ (Fold.d₀ V (e₀.symm v))))) =
      algebraMap S R s • q (e₀.symm v)
    rw [e₁.symm_apply_apply,IsScalarTower.algebraMap_smul]
    exact reduced (e₀.symm v)
  change algebraMap S R s • C.freePart.mkQ (LinearMap.id : Module.End R (Fold.cok V)) = 0
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((C.through _).mpr ⟨_,U.dual.j,g,fact⟩)

#print axioms originalFoldHomotopyFreeIdentity22
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery PointRecovery.Morita
open D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open Characteristic.K.HExt.Polar
open Periodic
set_option maxHeartbeats 2700000
set_option maxRecDepth 13500
set_option synthInstance.maxHeartbeats 175000
variable {I k R₀ : Type} [Field k] [CommRing R₀] [Algebra k R₀]
  [Fintype I] [DecidableEq I] [IsLocalRing R₀]
  {E : Equation k I R₀} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R₀ N] [Module.Finite R₀ N], Y.O}
  (p : Models E Y Γ)
local notation "S₄" => MvPowerSeries I k

/-- The witnesses are on p's actual chosen probe at Γ(k); all scalars
in the maximal ideal of the original R act as zero in its very own
stable-end cover.  Neither a change of representative nor a unit
compatibility of a merely k-linear stable equivalence is being used. -/
theorem originalKappaAssignedProbeMaximalKills22 (null : NullAt (p.probe (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀)))) :
    ∀ r ∈ IsLocalRing.maximalIdeal R₀, r • (p.rep.freeCover (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀))).identity = 0 := by
  letI := ambientAlgebra E
  let σ := algebraMap S₄ R₀
  let C := p.rep.freeCover (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀))
  let J : Ideal R₀ := LinearMap.ker (LinearMap.toSpanSingleton R₀ C.stable C.identity)
  have small (i : I) : σ (MvPowerSeries.X i) ∈ J :=
    originalFoldHomotopyFreeIdentity22 (hyp E) (p.probe (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀)))
      (MvPowerSeries.X i) (null.H i) C
  have pre : IsLocalRing.maximalIdeal S₄ ≤ Ideal.comap σ J := by
    rw [← BRTV.coordinate_max k I]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact small i
  have eq : Ideal.comap σ (IsLocalRing.maximalIdeal R₀) = IsLocalRing.maximalIdeal S₄ :=
    IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ (hyp E).onto)
  intro r hr
  obtain ⟨v,hv⟩ := (hyp E).onto r
  change σ v = r at hv
  subst r
  have hm : v ∈ Ideal.comap σ (IsLocalRing.maximalIdeal R₀) := hr
  exact pre (eq ▸ hm)

#print axioms originalKappaAssignedProbeMaximalKills22
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end

/-! Construction of the actual one-sided residue interface. -/
noncomputable section
set_option autoImplicit false
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery PointRecovery.Morita
open Characteristic.K.HExt.Polar Characteristic.K.HExt.Polar.BRTV
open Characteristic.K.Axis.MatrixBar.FirstJet
open FormalDiagonalHessian FormalDiagonalSubstitution DiagonalMixed DiagonalOrdinary
open DiagonalRight DiagonalCurved DiagonalWeights
open Periodic FiniteQuotient
open MvPowerSeries
set_option maxHeartbeats 2700000
set_option maxRecDepth 12500
set_option synthInstance.maxHeartbeats 190000
variable {I k R₀ : Type} [Field k] [CommRing R₀] [Algebra k R₀]
  [Fintype I] [DecidableEq I] [IsLocalRing R₀]
  {E : Equation k I R₀} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R₀ N] [Module.Finite R₀ N], Y.O}
  (p : Models E Y Γ) (image : ExactImage R₀ Y.G Γ)

/-- The actual residue object in p's original geometric enhancement. Its
identity does not vanish, but every scalar in the singular maximal ideal
kills that identity in the fixed stable cover. In particular the map on
End(k) is not inferred from any arbitrary k-linear equivalence. -/
def originalKappaResidueFromOneVacuum22
    {b : I → MvPowerSeries I k} (hb : Splits E.F b)
    (vac : p.singular.model.dg.Invertible
      (p.singular.coh.fromMap (M:=HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.cokernel (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ofEquiv E.coords) (point hb)) (N:=BRTV.Coh.residue R₀)
        (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.comparison (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ofEquiv E.coords) E.sing hb))) : p.rep.Residue (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀)) := by
  let C := p.rep.freeCover (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀))
  let m := IsLocalRing.maximalIdeal R₀
  let f := LinearMap.toSpanSingleton R₀ C.stable C.identity
  have kill : m ≤ LinearMap.ker f :=
    p.originalKappaAssignedProbeMaximalKills22 (p.originalKappaAssignedProbeNullAt22 hb vac)
  let ev : Module.End R₀ (R₀ ⧸ m) →ₗ[R₀] (R₀ ⧸ m) :=
    { toFun := fun g => g 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine { act := (m.liftQ f kill).comp ev, unit := ?_, nz := ?_ }
  · change (1 : R₀) • C.identity = C.identity
    exact one_smul _ _
  · let closed := BRTV.Singularity.FullSource.closed E.sing
    let a := BRTV.affine E.nz
    let r : Route (BRTV.free E.F) Y.enhancement := p.orlov.route p.atResidue closed a
    have mark : r.carries (point hb) (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀)) :=
      ⟨_,p.matrix.raw_at closed (point hb),_,p.coker a (point hb),_,
        Route.identifies vac,p.atResidue.residue⟩
    have alive : (BRTV.free E.F).dg.ident (point hb) ≠ 0 :=
      FibreSize.alive hb (minimal_split hb (nonlinear_origin E.sing))
    have alive' := (r.unit_alive mark).mp alive
    let e := (Y.B.gradeClass (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀)) (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀)) 0).trans (p.stable image (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀)))
    exact C.identity_from_element (e (Y.B.chain.table.ident (Γ (R₀ ⧸ IsLocalRing.maximalIdeal R₀))))
      (fun h => alive' (e.injective (h.trans (map_zero e).symm)))

#print axioms originalKappaResidueFromOneVacuum22
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
