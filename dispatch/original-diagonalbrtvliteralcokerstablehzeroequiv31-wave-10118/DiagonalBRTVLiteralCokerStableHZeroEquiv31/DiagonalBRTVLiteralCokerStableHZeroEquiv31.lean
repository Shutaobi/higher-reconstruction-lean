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

private theorem literalCokerStableZeroRead_add31 (aAff : Affine F)
    (x y : (LZ).Hom X Y 0) :
    literalCokerStableZeroRead31 s (x+y) =
      literalCokerStableZeroRead31 s x + literalCokerStableZeroRead31 s y := by
  let f : (LZ).Hom X Y 0 → sHom R (s.entryCok X.down).M (s.entryCok Y.down).M :=
    literalCokerStableZeroRead31 s
  let g : (LZ).ZMap X Y 0 →+ sHom R (s.entryCok X.down).M (s.entryCok Y.down).M :=
    literalCokerThroughOnCycles31 s
  change f (x+y) = f x + f y
  obtain ⟨x₀,hx⟩ := (exacts ((LZ).hom X Y) 0).mkQ_surjective x
  obtain ⟨y₀,hy⟩ := (exacts ((LZ).hom X Y) 0).mkQ_surjective y
  have hx' : Table.degreeZero x₀ = x := hx
  have hy' : Table.degreeZero y₀ = y := hy
  have hxy : Table.degreeZero (x₀+y₀) = x+y :=
    (map_add (cls ((LZ).hom X Y) 0) x₀ y₀).trans (congrArg₂ (·+·) hx' hy')
  have hxf : g x₀ = f x :=
    (literalCokerStableZeroRead_class31 s aAff x₀).symm.trans (congrArg f hx')
  have hyf : g y₀ = f y :=
    (literalCokerStableZeroRead_class31 s aAff y₀).symm.trans (congrArg f hy')
  calc
    f (x+y) = f (Table.degreeZero (x₀+y₀)) := congrArg f hxy.symm
    _ = g (x₀+y₀) := literalCokerStableZeroRead_class31 s aAff (x₀+y₀)
    _ = g x₀ + g y₀ := map_add g x₀ y₀
    _ = f x + f y := congrArg₂ (·+·) hxf hyf

def literalCokerStableHZeroMap31 (aAff : Affine F) (X Y : Z2.Label F) :
    (LZ).Hom X Y 0 →+ sHom R (s.entryCok X.down).M (s.entryCok Y.down).M where
  toFun := literalCokerStableZeroRead31 s
  map_zero' := literalCokerStableZeroRead_zero31 s aAff (X:=X) (Y:=Y)
  map_add' := literalCokerStableZeroRead_add31 s aAff (X:=X) (Y:=Y)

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
