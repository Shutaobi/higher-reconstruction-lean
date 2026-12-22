import HigherReconstruction.DiagonalBRTVLiteralCokerThroughQuotient31

/-! Original degree-zero H⁰ realizes the ordinary frozen stable
cross-Hom quotient of the same two literal Cokers. Both directions read
the exact same representatives. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (cls cls_pick pick exacts)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) {X Y : Z2.Label F}

local notation "sNulls" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.nulls
local notation "sHom" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.StableHom
private abbrev literalCokerStableZeroTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "LZ" => literalCokerStableZeroTable31 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private def literalCokerStableZeroRead31 (z : (LZ).Hom X Y 0) :
    sHom R (s.entryCok X.down).M (s.entryCok Y.down).M :=
  literalCokerThroughOnCycles31 s (pick ((LZ).hom X Y) 0 z)

private theorem literalCokerStableZeroRead_class31 (aAff : Affine F)
    (x : (LZ).ZMap X Y 0) :
    literalCokerStableZeroRead31 s (Table.degreeZero x) = literalCokerThroughOnCycles31 s x := by
  let qx : (LZ).Hom X Y 0 := Table.degreeZero x
  let xp : (LZ).ZMap X Y 0 := pick ((LZ).hom X Y) 0 qx
  have hq : Table.degreeZero xp = Table.degreeZero x := cls_pick qx
  change literalCokerThroughOnCycles31 s xp = literalCokerThroughOnCycles31 s x
  exact (literalCokerThrough_class_iff_degreeZero31 s aAff xp x).mpr hq

private theorem literalCokerStableZeroRead_zero31 (aAff : Affine F) :
    literalCokerStableZeroRead31 s (X:=X) (Y:=Y) 0 = 0 := by
  let f : (LZ).Hom X Y 0 → sHom R (s.entryCok X.down).M (s.entryCok Y.down).M :=
    literalCokerStableZeroRead31 s
  let z : (LZ).ZMap X Y 0 := 0
  have hz : Table.degreeZero z = 0 := map_zero (cls ((LZ).hom X Y) 0)
  change f 0 = 0
  calc
    f 0 = f (Table.degreeZero z) := congrArg f hz.symm
    _ = literalCokerThroughOnCycles31 s z := literalCokerStableZeroRead_class31 s aAff z
    _ = 0 := map_zero (literalCokerThroughOnCycles31 s (X:=X) (Y:=Y))

/-- Isolate the additive calculation from the literal matrix carriers.
The surjective map is the existing degree-zero class map, not an additional quotient. -/
private def literalCokerStableAddRead31 {A B C : Type u}
    [AddMonoid A] [AddMonoid B] [AddMonoid C]
    (q : A →+ B) (hq : Function.Surjective q) (p : A →+ C) (f : B → C)
    (hzero : f 0 = 0) (hread : ∀ a, f (q a) = p a) : B →+ C where
  toFun := f
  map_zero' := hzero
  map_add' x y := by
    obtain ⟨a,rfl⟩ := hq x
    obtain ⟨b,rfl⟩ := hq y
    calc
      f (q a + q b) = f (q (a+b)) := congrArg f (q.map_add a b).symm
      _ = p (a+b) := hread (a+b)
      _ = p a + p b := p.map_add a b
      _ = f (q a) + f (q b) := congrArg₂ (·+·) (hread a).symm (hread b).symm

def literalCokerStableHZeroMap31 (aAff : Affine F) (X Y : Z2.Label F) :
    (LZ).Hom X Y 0 →+ sHom R (s.entryCok X.down).M (s.entryCok Y.down).M := by
  let q : (LZ).ZMap X Y 0 →+ (LZ).Hom X Y 0 := (cls ((LZ).hom X Y) 0).toAddMonoidHom
  let p : (LZ).ZMap X Y 0 →+ sHom R (s.entryCok X.down).M (s.entryCok Y.down).M :=
    literalCokerThroughOnCycles31 s
  let f : (LZ).Hom X Y 0 → sHom R (s.entryCok X.down).M (s.entryCok Y.down).M :=
    literalCokerStableZeroRead31 s
  have hq : Function.Surjective q := (exacts ((LZ).hom X Y) 0).mkQ_surjective
  have hzero : f 0 = 0 := literalCokerStableZeroRead_zero31 s aAff (X:=X) (Y:=Y)
  have hread (a : (LZ).ZMap X Y 0) : f (q a) = p a :=
    literalCokerStableZeroRead_class31 s aAff a
  exact literalCokerStableAddRead31 q hq p f hzero hread

theorem literalCokerStableHZeroMap_class31 (aAff : Affine F) (x : (LZ).ZMap X Y 0) :
    literalCokerStableHZeroMap31 s aAff X Y (Table.degreeZero x) =
      literalCokerThroughOnCycles31 s x :=
  literalCokerStableZeroRead_class31 s aAff x

private theorem literalCokerStableHZeroMap_injective31 (aAff : Affine F)
    (X Y : Z2.Label F) : Function.Injective (literalCokerStableHZeroMap31 s aAff X Y) := by
  let f : (LZ).Hom X Y 0 →+ sHom R (s.entryCok X.down).M (s.entryCok Y.down).M :=
    literalCokerStableHZeroMap31 s aAff X Y
  change Function.Injective f
  intro x y h
  obtain ⟨x₀,hx⟩ := (exacts ((LZ).hom X Y) 0).mkQ_surjective x
  obtain ⟨y₀,hy⟩ := (exacts ((LZ).hom X Y) 0).mkQ_surjective y
  have hx' : Table.degreeZero x₀ = x := hx
  have hy' : Table.degreeZero y₀ = y := hy
  have hxf : f (Table.degreeZero x₀) = literalCokerThroughOnCycles31 s x₀ :=
    literalCokerStableHZeroMap_class31 s aAff x₀
  have hyf : f (Table.degreeZero y₀) = literalCokerThroughOnCycles31 s y₀ :=
    literalCokerStableHZeroMap_class31 s aAff y₀
  have hxy : literalCokerThroughOnCycles31 s x₀ = literalCokerThroughOnCycles31 s y₀ :=
    hxf.symm.trans ((congrArg (fun t => f t) hx').trans
      (h.trans ((congrArg (fun t => f t) hy'.symm).trans hyf)))
  exact hx'.symm.trans
    (((literalCokerThrough_class_iff_degreeZero31 s aAff x₀ y₀).mp hxy).trans hy')

private theorem literalCokerStableHZeroMap_surjective31 (aAff : Affine F)
    (X Y : Z2.Label F) : Function.Surjective (literalCokerStableHZeroMap31 s aAff X Y) := by
  intro z
  let N : Submodule R ((s.entryCok X.down).M →ₗ[R] (s.entryCok Y.down).M) :=
    sNulls R (s.entryCok X.down).M (s.entryCok Y.down).M
  obtain ⟨g,hg⟩ := N.mkQ_surjective z
  obtain ⟨x,hx⟩ := originalLiteralCoker_lift31 s aAff.nonzerodivisor g
  have hq : N.mkQ (s.onLiteralClosedCoker31 x) = N.mkQ g :=
    congrArg (fun t => N.mkQ t) hx
  have hre : literalCokerStableHZeroMap31 s aAff X Y (Table.degreeZero x) =
      literalCokerThroughOnCycles31 s x := literalCokerStableHZeroMap_class31 s aAff x
  refine ⟨Table.degreeZero x, hre.trans ?_⟩
  change N.mkQ (s.onLiteralClosedCoker31 x) = z
  exact hq.trans hg

def literalCokerStableHZeroEquiv31 (aAff : Affine F) (X Y : Z2.Label F) :
    (LZ).Hom X Y 0 ≃+ sHom R (s.entryCok X.down).M (s.entryCok Y.down).M :=
  AddEquiv.ofBijective (literalCokerStableHZeroMap31 s aAff X Y)
    ⟨literalCokerStableHZeroMap_injective31 s aAff X Y,
      literalCokerStableHZeroMap_surjective31 s aAff X Y⟩

theorem literalCokerStableHZeroEquiv_class31 (aAff : Affine F) (x : (LZ).ZMap X Y 0) :
    literalCokerStableHZeroEquiv31 s aAff X Y (Table.degreeZero x) =
      literalCokerThroughOnCycles31 s x :=
  literalCokerStableHZeroMap_class31 s aAff x

#print axioms literalCokerStableHZeroMap_class31
#print axioms literalCokerStableHZeroEquiv31
#print axioms literalCokerStableHZeroEquiv_class31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
