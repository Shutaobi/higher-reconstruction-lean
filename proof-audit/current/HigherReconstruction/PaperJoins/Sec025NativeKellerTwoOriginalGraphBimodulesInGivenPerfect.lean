import HigherReconstruction.PaperJoins.Sec025OriginalSamePTwoGeneratorsGivenPerfect
import HigherReconstruction.DiagonalGraphSingleton
import HigherReconstruction.DiagonalWalkCoeffs
import HigherReconstruction.DiagonalRightCone

/-! The two graph bimodules at the actual, untwisted generators of the
same perfect target.  In particular the cone in Table.Hull is an actual
quasi-isomorphism of right dg modules, not just an exact triangle of H⁰.
No Hochschild invariance hypothesis is used in these statements. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalTower
universe u v w
variable {k : Type u} [Field k] {O : Type w} (B : Table.{u,v,w} k O)

/-- The already defined strict right-module calculus at the universe of
this particular table (the preexisting `DGRight.src` is Type 0). -/
def kellerTableSource25 : DiagonalRight.Source.{u,v,w} k where
  Obj := O
  arrows := B.hom
  unit := B.id
  mul _ _ f g := B.m rfl f g

def kellerGraphYoneda25 (z : O) : ModuleR (kellerTableSource25 B) where
  c W := B.hom W z
  act {X Y} _ _ _ e := (B.m (a:=X) (b:=Y) (c:=z) e).flip
  unital _ _ x := (B.unit x).2
  assoc _ _ _ x g f := B.assoc rfl rfl x g f
  leibniz _ _ x f := B.leibniz rfl x f

def kellerSingletonIn25 (z : O) : (single (B.atLabel z)).Embedding B :=
  ⟨fun _ => z,(single (B.atLabel z)).identity⟩

theorem kellerSingletonFull25 (z : O) : Walk.Total (kellerSingletonIn25 B z) :=
  fun _ _ _ => Function.bijective_id

/-- This is precisely Keller's (X(b,*)=B(b,j(*))); it is a row of
the existing triangular graph, not a reference to an arbitrary bimodule. -/
theorem kellerGraph_is_originalRepresentable25 (z W : O) :
    (Graph.glue (kellerSingletonIn25 B z)).hom (Sum.inr W) (Sum.inl ()) =
      (kellerGraphYoneda25 B z).c W := rfl

variable {B} {X Y Z : O}

/-- Postcomposition by the literal closed arrow of a Table.Test. -/
private def yoPost25 (f : B.ZMap X Y 0) :
    Natural (kellerGraphYoneda25 B X) (kellerGraphYoneda25 B Y) where
  atObj W := post W f
  natural _ _ _ e g y := (B.reassoc (zero_add _) e e (zero_add _) f.val y g).symm

/-- This supplies the nontrivial naturality in the test variable, required
before applying Keller's compact-generator criterion to Table.Hull. -/
def kellerRightCone25 (d : B.Test X Y Z) :
    Natural (coneOf (yoPost25 d.f)) (kellerGraphYoneda25 B Z) where
  atObj W := d.check W
  natural n q s e g x := by
    change B.m (zero_add s) d.i.val (B.m e x.1 g) +
        B.m (show -1+(s+1)=s by omega) d.h
          (B.m (show (n+1)+q=s+1 by omega) x.2 g) =
      B.m e (B.m (zero_add n) d.i.val x.1 +
        B.m (show -1+(n+1)=n by omega) d.h x.2) g
    rw [map_add,LinearMap.add_apply]
    exact congrArg₂ (· + ·)
      ((B.reassoc (zero_add n) e e (zero_add s) d.i.val x.1 g).symm)
      ((B.reassoc (show -1+(n+1)=n by omega) e
        (show (n+1)+q=s+1 by omega) (show -1+(s+1)=s by omega) d.h x.2 g).symm)

theorem kellerRightCone_isQuasi25 (d : B.Test X Y Z) (h : d.represents) :
    (kellerRightCone25 d).QuasiIso := fun W => h W

#print axioms kellerRightCone_isQuasi25
#print axioms kellerGraph_is_originalRepresentable25
end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.Comparison
open MvPowerSeries FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open PointRecovery PointRecovery.Morita HHPrimitive
universe u v w
variable {k : Type u} [Field k] [CharZero k]
  {I I' : Type u} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type v} {J' : Type w} [Fintype J] [Fintype J']
  {R R' : Type u} [CommRing R] [CommRing R']
  [Algebra k R] [Algebra k R'] [IsLocalRing R] [IsLocalRing R']

/-- The chosen route sends the left marked object to this T; both actual
Koszul end models occur at the very objects at which Keller restricts.
The Nonempty zigzags assert accessibility of the coordinate models,
NOT equality of transports induced by arbitrary choices of zigzag. -/
theorem originalTwoKellerGeneratorEndsOfThisPerfect25
    {D : Split k I J} {E : Split k I' J'} {S : Singularity k R} {S' : Singularity k R'}
    {e : R ≃ₐ[k] Hyp D.potential} {e' : R' ≃ₐ[k] Hyp E.potential}
    (U : Singularity.Comparison D e S) (V : Singularity.Comparison E e' S')
    (nz : D.potential ≠ 0) (nz' : E.potential ≠ 0)
    (p : OnPerfect S.supported S'.supported) {T : S'.supported.Obj}
    (a : Singularity.AtRegular (S:=S') (S':=S) (p.descend (U.eligible nz) (V.eligible nz'))
      E.normalized.cols D.normalized.cols T) :
    let B := p.right.model.dg
    let zF := p.right.yoneda.obj T
    let zK := p.right.yoneda.obj S'.marked
    p.equiv.carries (p.left.yoneda.obj S.marked) zF ∧
    Nonempty (COS.Zigzag (Assemble.dg (HExt.model D.normalized.cols false))
      (Assemble.dg (B.atLabel zF))) ∧
    Nonempty (COS.Zigzag (Assemble.dg (HExt.model E.normalized.cols false))
      (Assemble.dg (B.atLabel zK))) ∧
    ∀ z, z = zF ∨ z = zK →
      Table.Walk.Total (Table.kellerSingletonIn25 B z) ∧ (∀ L, B.Hull z L) ∧
      ∀ L, (Table.Graph.glue (Table.kellerSingletonIn25 B z)).hom (Sum.inr L) (Sum.inl ()) =
        (Table.kellerGraphYoneda25 B z).c L := by
  intro B zF zK
  have h := originalSelectedTwoGeneratorsInGivenPerfect25 U V nz nz' p a
  have ey (z : S'.supported.Obj) : Nonempty (COS.Zigzag
      (Assemble.dg (S'.supported.dg.atLabel z)) (Assemble.dg (B.atLabel (p.right.yoneda.obj z)))) :=
    Assemble.assembled (.right (p.right.yoneda.arrow.algebra z) (p.right.yoneda.arrow.checked z))
  refine ⟨h.1,⟨a.right.some.concat (ey T).some⟩,
    ⟨a.left.some.concat (ey S'.marked).some⟩,?_⟩
  intro z hz
  refine ⟨Table.kellerSingletonFull25 B z,?_,Table.kellerGraph_is_originalRepresentable25 B z⟩
  rcases hz with rfl | rfl
  · exact h.2.1
  · exact h.2.2

#print axioms originalTwoKellerGeneratorEndsOfThisPerfect25
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.Comparison
end
