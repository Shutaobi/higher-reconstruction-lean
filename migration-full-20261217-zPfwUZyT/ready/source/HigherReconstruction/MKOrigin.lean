import HigherReconstruction.KPChart
import HigherReconstruction.DiagonalBRTVRaw
import HigherReconstruction.DiagonalEnhancementRestrict
import HigherReconstruction.KJBase
import HigherReconstruction.DiagonalBRTVReplete
import HigherReconstruction.DiagonalKnorrerEligible

/-!
# One fixed enhancement of Sing: density of the original module inclusion

A quasi-fully faithful dg inclusion of the marked module image is
essentially surjective, *without assuming it is*. This uses the actual
finite matrix comparison, its cokernel formula and splitting finite
matrix idempotents over the original complete local base. It is not
a comparison between two different hypersurfaces.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (onH onH_bij)
open DiagonalTriangle
universe u v w
variable {k : Type u} [Field k] {S : Type w}
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 130000

namespace Table
variable {L M : Table.{u,v,w} k S} {x y : S}

/-- Lift both inverses on H⁰ and test both products on the original
Hom cohomology. No full faithfulness in the raw degree zero is used. -/
theorem Arrow.reflectMatch (F : L.Arrow M) (m : M.Match x y) :
    Nonempty (L.Match x y) := by
  obtain ⟨a,ha⟩ := (onH_bij _ (F.quasi x y) 0).surjective (degreeZero m.f)
  obtain ⟨b,hb⟩ := (onH_bij _ (F.quasi y x) 0).surjective (degreeZero m.g)
  have inv : L.Invertible a := by
    refine ⟨b,?_,?_⟩
    · apply (onH_bij _ (F.quasi x x) 0).injective
      rw [F.composition,F.identity,ha,hb]
      exact m.gf
    · apply (onH_bij _ (F.quasi y y) 0).injective
      rw [F.composition,F.identity,ha,hb]
      exact m.fg
  exact inv.matching

theorem Path.matching_iff (p : L.Path M) (i j : S) :
    Nonempty (L.Match i j) ↔ Nonempty (M.Match i j) := by
  induction p with
  | right f => exact ⟨fun a => f.mapMatch a.some, fun b => f.reflectMatch b.some⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
end Table

/-- Restrict one and the same specified route to this pair. Images
can agree up to H⁰-isomorphism and need not be definitionally equal. -/
theorem Route.reflects_pair {C D : Category.{u,v,w} k} (r : Route C D)
    {a b : C.Obj} {c d : D.Obj} (ha : r.carries a c) (hb : r.carries b d)
    (m : Nonempty (D.dg.Match c d)) : Nonempty (C.dg.Match a b) := by
  have p := r.restrict (fun i : Bool => if i then b else a)
    (fun i : Bool => if i then d else c) (by rintro (_|_); exact ha; exact hb)
  obtain ⟨g⟩ := m
  have q := (p.matching_iff false true).mpr ⟨⟨g.f,g.g,g.gf,g.fg⟩⟩
  exact Table.ofFull q.some

end HigherReconstruction.PointRecovery.Morita
end

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar
open Periodic
set_option maxRecDepth 13000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 190000
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I]
  {E : Equation k I R}
  {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ)

local notation "P₀" => BRTV.Fibre.ofEquiv E.coords

/-- Stronger than density: the chosen object is the image of the
literal odd-to-even cokernel of a finite MF for this E.F. -/
theorem cokernel_cover (y : p.singular.model.Obj) :
    ∃ V : (BRTV.free E.F).Obj,
      Nonempty (p.singular.model.dg.Match
        (p.includeΓ.obj (Γ ((P₀).cokernel V).M)) y) := by
  have closed : Table.Karoubi.closed (BRTV.free E.F).dg :=
    BRTV.Singularity.FullSource.closed E.sing
  let r := p.orlov.forward (BRTV.affine E.nz)
  obtain ⟨z,hz⟩ := r.total.1 y
  obtain ⟨V,hV⟩ := (p.matrix.raw closed).total.2 z
  have im : Nonempty (p.matrix.model.dg.Match (p.matrix.includeFree.obj V) z) := hV
  have ret := r.reflects_pair (p.coker (BRTV.affine E.nz) V) hz im
  exact ⟨V,(p.module ((P₀).cokernel V)).some.combine ret.some⟩

def inclusion : QuasiEquivalence Y.enhancement p.singular.model where
  toEmbedding := p.includeΓ
  dense y := by
    obtain ⟨V,hV⟩ := p.cokernel_cover y
    exact ⟨Γ ((P₀).cokernel V).M,hV⟩

theorem same_embedding : p.inclusion.toEmbedding = p.includeΓ := rfl

variable [IsLocalRing R]
def atResidue : BRTV.Presentation p.singular Y.B (Γ (R ⧸ IsLocalRing.maximalIdeal R)) where
  identify := .forward p.inclusion
  residue := p.module (BRTV.Coh.residue R)

theorem same_cokernel (V : (BRTV.free E.F).Obj) :
    p.atResidue.identify.carries (Γ ((P₀).cokernel V).M)
      (p.singular.coh.atModule ((P₀).cokernel V)) :=
  p.module ((P₀).cokernel V)

variable [CharZero k] (m : Morse k)
/-- Pointed comparison assumptions only for the second presentation:
the chosen ordinary finite-free model of the Morse normalization of
the very same equation. No inclusion or residue mark is included. -/
structure Normalization where
  comparison : BRTV.Orlov (BRTV.Source.presentation (E.split m) (E.chart m)) p.singular
    (BRTV.ordinary (E.split m).normalized.potential)
  coker : comparison.Entry
  pv : BRTV.Koszul (BRTV.Source.presentation (E.split m) (E.chart m)) p.singular
  cones : Y.B.ConeConvention

/-- Remaining normalized inputs refer to this very singularity model.
The first component uses the unchanged module embedding. -/
def normalized (t : p.Normalization m) :
    BRTV.Source.Raw (E.split m) (E.chart m) Y.B (Γ (R ⧸ IsLocalRing.maximalIdeal R)) :=
  ⟨p.singular,p.atResidue,t.comparison,t.coker,t.pv,t.cones⟩

theorem normalized_same (t : p.Normalization m) :
    (p.normalized m t).original.identify = Route.forward p.inclusion := rfl

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PointRecovery.Morita.Table.Arrow.reflectMatch
#print axioms HigherReconstruction.PointRecovery.Morita.Table.Path.matching_iff
#print axioms HigherReconstruction.PointRecovery.Morita.Route.reflects_pair
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.cokernel_cover
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.inclusion
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.same_embedding
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.atResidue
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.same_cokernel
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.Normalization
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.normalized
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.normalized_same
