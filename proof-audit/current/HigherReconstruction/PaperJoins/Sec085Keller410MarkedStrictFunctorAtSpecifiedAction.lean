import HigherReconstruction.PaperJoins.Sec085KellerSYActualPretriangulatedAndHZeroKaroubiTransport
import HigherReconstruction.PaperJoins.Sec085CanonicalOriginalSYLeftHalfNoTriangulationPorts
import HigherReconstruction.HHPeriodLiteralSquare
import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31
/-! Keller 4.10 for one chosen right-regular source and Booth 4.3.8
(Kalck–Yang 5.5) for the ordinary Verdier singularity category of a
complete local hypersurface. CW93 identifies that original category with
the genuine underlying H⁰ SY table; the old model has exactly its object
labels and H⁰ isomorphisms. No exact lift, Λ restriction, or arbitrary
all-degree agreement is an external input. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive.COS HHBarMap.DGSide Periodic PointRecovery.Morita CategoryTheory
universe u v w x j n
set_option autoImplicit false

/-- Transfer actual split projectors along an ordinary equivalence; its
counit is inserted, not assumed to be a definitional identity on objects. -/
theorem actualOriginalKaroubiAfterEquivalence85 {A : Type w} {B : Type x}
    [CategoryTheory.Category.{j} A] [CategoryTheory.Category.{n} B] (E : A ≌ B)
    (hA : GenuineHZeroKaroubian85 A) : GenuineHZeroKaroubian85 B := by
  intro X p hp
  obtain ⟨Y,i,r,hir,hri⟩ := hA (E.inverse.obj X) (E.inverse.map p)
    (by rw [← E.inverse.map_comp, hp])
  let c := E.counitIso.app X
  refine ⟨E.functor.obj Y, E.functor.map i ≫ c.hom, c.inv ≫ E.functor.map r, ?_, ?_⟩
  · simp only [CategoryTheory.Category.assoc, Iso.hom_inv_id_assoc, ← E.functor.map_comp, hir, E.functor.map_id]
  · calc
      (c.inv ≫ E.functor.map r) ≫ (E.functor.map i ≫ c.hom) =
          c.inv ≫ E.functor.map (r ≫ i) ≫ c.hom := by
            simp only [CategoryTheory.Category.assoc, E.functor.map_comp]
      _ = c.inv ≫ E.functor.map (E.inverse.map p) ≫ c.hom := by rw [hri]
      _ = c.inv ≫ c.hom ≫ p :=
        congrArg (fun t => c.inv ≫ t) (E.counitIso.hom.naturality p)
      _ = p := c.inv_hom_id_assoc p

section LiftRead
variable {k : Type u} [Field k] {P Y : Periodic.Cat.World.{u,v} k}
variable {D : AlgebraDG k} (q : P.O) (edge : Edge D (P.B.endDG q))
variable (g : KellerNativeMap85 P Y)

/-- The action equality includes the object equality. Eliminating it
yields both its strict mark on the old target and the all-degree H*
comparison, without a separate transport choice. -/
def actualAllGradesOfKellerLiteralArrow85 (a : KellerOneObjectAction85 D Y)
    (h : (show KellerOneObjectAction85 D P from ⟨q,edge.f⟩).post g = a) :
    {m : Y.G.Iso (g.obj q) a.pt 0 // ∀ (i : ℤ) (z : H D i),
      m.transport i (g.graded.atDeg q q i (P.B.cohom q q i (edge.f.onH i z))) =
          Y.B.cohom a.pt a.pt i (a.act.onH i z)} := by
  cases h
  refine ⟨Periodic.Cat.Iso.refl Y.G (g.obj q), ?_⟩
  intro i z
  apply Subtype.ext
  change Y.G.mul (Y.G.mul (Y.G.one (g.obj q))
      (g.graded.map (P.B.cohom q q i (edge.f.onH i z)).val)) (Y.G.one (g.obj q)) =
    (Y.B.cohom (g.obj q) (g.obj q) i ((edge.f.thenMap (g.dg.endMap q)).onH i z)).val
  rw [Y.G.one_mul,Y.G.mul_one,StrictDG.thenMap_H,g.dg.endMap_H]
  exact g.dg.square q q i (edge.f.onH i z)
end LiftRead

namespace Modifying
open HHPrimitive HHPrimitive.COS HHBarMap.DGSide Periodic
open Periodic.Cat Periodic.Cat.DG
open FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic PointRecovery.Morita
set_option maxRecDepth 17000
set_option maxHeartbeats 3900000
variable (k R M : Type) [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M] [Nontrivial ((C R M).A k)]
variable (Perf : Periodic.Cat.Perfect.{0,1} k)
abbrev actualKellerOriginalSourceDG85 : AlgebraDG k := full ((C R M).data k)
local notation "Dfull" => actualKellerOriginalSourceDG85 k R M
local notation "SΓ" => actualOriginalSYChosenFiniteModuleQuotient85 k R
/-- The actual image of the literal column Λe. It is defined using the
finite-module instance fixed in the original marked Booth functor. -/
abbrev actualKellerOriginalRegularColumn85 : (SΓ).Y.O :=
  let S := actualOriginalSYChosenFiniteModuleQuotient85 k R
  @S.Γ (FreeComponent.Column R M) _ _ (ExactImage.finiteColumn R M)
local notation "Qcol" => actualKellerOriginalRegularColumn85 k R M

abbrev actualKellerOriginalRegularEnd85 : AlgebraDG k :=
  (SΓ).Y.B.endDG Qcol
local notation "Qend" => actualKellerOriginalRegularEnd85 k R M
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)

/-- KY 5.5 / Booth 4.3.8 applied on the actual original double Verdier
quotient of a complete local hypersurface, before any SY or old-world
coordinates. `Equation` supplies the original complete formal power series
quotient by one nonzero element. -/
def BoothKY438OnOrdinaryFormalHypersurface85 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Equation k I R →
    GenuineHZeroKaroubian85 (SecondDerived31 R)

/-- This computes the marked functor for the caller's very chosen
strict Q-action (the one later used by Booth's nonpositive theorem).
The return proves strict object equality and every cohomology square;
a marked lift, normalized contraction, and equality of independently
chosen comparison maps are not inputs. -/
def actualBoothRegularFunctorAtSpecifiedActionViaKeller410_85
    {I : Type} [Fintype I] [DecidableEq I] (E : Equation k I R)
    (cw : CW93PublishedFiniteStatement31 k R)
    (ky : BoothKY438OnOrdinaryFormalHypersurface85 k R)
    (pre : (S₀).model.dg.Pretriangulated)
    {V : Type w} [CategoryTheory.Category.{j} V] {F : KellerTabuada410ModelFrame85 V}
    (a : GenuineKellerRightSource85 F Perf Dfull)
    (b : GenuineKellerRightTarget85 a (SΓ).Y)
    (ψ₀ : StrictDG (Dfull).W (Dfull).d (Qend).W (Qend).d) :
    {u : ActualRegularBoothFunctorAtQuotient85 SΓ Perf M //
      u.f u.Q = Qcol ∧ ∀ (n : ℤ) (z : COS.H Dfull n),
        u.column.transport n (u.F.atDeg u.Q u.Q n
          ((Perf.perf Dfull).B.cohom u.Q u.Q n (u.src.f.onH n z))) =
        (SΓ).Y.B.cohom Qcol Qcol n (ψ₀.onH n z)} := by
  let s := BRTV.Fibre.ofEquiv (F:=E.F) E.coords
  have hKar := actualOriginalKaroubiAfterEquivalence85
    (actualSYReferenceSecondEquiv31 k s cw) (ky I E)
  let ψ : KellerOneObjectAction85 Dfull (SΓ).Y := ⟨Qcol,ψ₀⟩
  let g := actualKellerStrictLiftFromMoritaFibrancy85 a b
    (actualSYOldWorldPretriangulatedFromOriginal85 (S₀).model.dg pre)
    (actualSYOldWorldKaroubiFromOriginalHZero85 (S₀).model.dg hKar) ψ
  let m := actualAllGradesOfKellerLiteralArrow85 a.q a.edge g.val ψ g.property
  let u : ActualRegularBoothFunctorAtQuotient85 SΓ Perf M :=
    ⟨g.val.obj,g.val.graded,a.q,a.generator,g.val.dg,a.edge,m.val⟩
  exact ⟨u,congrArg (fun t : KellerOneObjectAction85 Dfull (SΓ).Y => t.pt) g.property,m.property⟩

#print axioms actualBoothRegularFunctorAtSpecifiedActionViaKeller410_85
end Modifying
#print axioms actualAllGradesOfKellerLiteralArrow85
#print axioms actualOriginalKaroubiAfterEquivalence85
end HigherReconstruction.PeifferBar.Adjoined
end
