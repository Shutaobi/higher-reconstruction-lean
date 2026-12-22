import HigherReconstruction.DiagonalBRTVLiteralCokerThroughQuotient31

/-! Original degree-zero H⁰ realizes the ordinary frozen stable
cross-Hom quotient of the same two literal Cokers. Both directions
read exactly the same representatives. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
open DiagonalClasses (cls cls_pick pick exacts)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (aAff : Affine F)
  {X Y : Z2.Label F}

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

private theorem literalCokerStableZeroRead_class31 (x : (LZ).ZMap X Y 0) :
    literalCokerStableZeroRead31 s (Table.degreeZero x) = literalCokerThroughOnCycles31 s x :=
  (literalCokerThrough_class_iff_degreeZero31 s aAff
    (pick ((LZ).hom X Y) 0 (Table.degreeZero x)) x).mpr (cls_pick (Table.degreeZero x))

def literalCokerStableHZeroMap31 (X Y : Z2.Label F) :
    (LZ).Hom X Y 0 →+ sHom R (s.entryCok X.down).M (s.entryCok Y.down).M where
  toFun := literalCokerStableZeroRead31 s
  map_zero' := by
    let f := literalCokerStableZeroRead31 s (X:=X) (Y:=Y)
    let z : (LZ).ZMap X Y 0 := 0
    have hz : Table.degreeZero z = 0 := map_zero (cls ((LZ).hom X Y) 0)
    calc
      f 0 = f (Table.degreeZero z) := congrArg f hz.symm
      _ = literalCokerThroughOnCycles31 s z := literalCokerStableZeroRead_class31 s aAff z
      _ = 0 := map_zero (literalCokerThroughOnCycles31 s)
  map_add' x y := by
    let f := literalCokerStableZeroRead31 s (X:=X) (Y:=Y)
    obtain ⟨x₀,hx⟩ := (exacts ((LZ).hom X Y) 0).mkQ_surjective x
    obtain ⟨y₀,hy⟩ := (exacts ((LZ).hom X Y) 0).mkQ_surjective y
    have hx' : Table.degreeZero x₀ = x := hx
    have hy' : Table.degreeZero y₀ = y := hy
    have hxy : Table.degreeZero (x₀+y₀) = x+y :=
      (map_add (cls ((LZ).hom X Y) 0) x₀ y₀).trans (congrArg₂ (·+·) hx' hy')
    have hxf : literalCokerThroughOnCycles31 s x₀ = f x :=
      (literalCokerStableZeroRead_class31 s aAff x₀).symm.trans (congrArg f hx')
    have hyf : literalCokerThroughOnCycles31 s y₀ = f y :=
      (literalCokerStableZeroRead_class31 s aAff y₀).symm.trans (congrArg f hy')
    calc
      f (x+y) = f (Table.degreeZero (x₀+y₀)) := congrArg f hxy.symm
      _ = literalCokerThroughOnCycles31 s (x₀+y₀) := literalCokerStableZeroRead_class31 s aAff _
      _ = literalCokerThroughOnCycles31 s x₀ + literalCokerThroughOnCycles31 s y₀ :=
        map_add (literalCokerThroughOnCycles31 s) x₀ y₀
      _ = f x + f y := congrArg₂ (·+·) hxf hyf

theorem literalCokerStableHZeroMap_class31 (x : (LZ).ZMap X Y 0) :
    literalCokerStableHZeroMap31 s aAff X Y (Table.degreeZero x) =
      literalCokerThroughOnCycles31 s x :=
  literalCokerStableZeroRead_class31 s aAff x

def literalCokerStableHZeroEquiv31 (X Y : Z2.Label F) :
    (LZ).Hom X Y 0 ≃+ sHom R (s.entryCok X.down).M (s.entryCok Y.down).M := by
  apply AddEquiv.ofBijective (literalCokerStableHZeroMap31 s aAff X Y)
  constructor
  · intro x y h
    obtain ⟨x₀,rfl⟩ := (exacts ((LZ).hom X Y) 0).mkQ_surjective x
    obtain ⟨y₀,rfl⟩ := (exacts ((LZ).hom X Y) 0).mkQ_surjective y
    change literalCokerStableHZeroMap31 s aAff X Y (Table.degreeZero x₀) =
      literalCokerStableHZeroMap31 s aAff X Y (Table.degreeZero y₀) at h
    simp only [literalCokerStableHZeroMap_class31] at h
    exact (literalCokerThrough_class_iff_degreeZero31 s aAff x₀ y₀).mp h
  · intro z
    let N := sNulls R (s.entryCok X.down).M (s.entryCok Y.down).M
    obtain ⟨g,rfl⟩ := N.mkQ_surjective z
    obtain ⟨x,hx⟩ := originalLiteralCoker_lift31 s aAff.nonzerodivisor g
    refine ⟨Table.degreeZero x, (literalCokerStableHZeroMap_class31 s aAff x).trans ?_⟩
    change N.mkQ (s.onLiteralClosedCoker31 x) = N.mkQ g
    exact congrArg (fun z => N.mkQ z) hx

theorem literalCokerStableHZeroEquiv_class31 (x : (LZ).ZMap X Y 0) :
    literalCokerStableHZeroEquiv31 s aAff X Y (Table.degreeZero x) =
      literalCokerThroughOnCycles31 s x :=
  literalCokerStableHZeroMap_class31 s aAff x

#print axioms literalCokerStableHZeroMap_class31
#print axioms literalCokerStableHZeroEquiv31
#print axioms literalCokerStableHZeroEquiv_class31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
