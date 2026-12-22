import HigherReconstruction.KHGrade

/-! Reading an arbitrary homogeneous probe arrow, with all integer grades retained. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open PointRecovery.Morita PointRecovery.Morita.Z2 DiagonalRight DiagonalRect
open HHPrimitive Roll Unroll
universe u v
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 170000
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] {m n : ℕ} {f : S}
  {i j l : ℤ}
open Characteristic.Upper DiagonalWeights BarCoderivation
variable (F : MF S f m n)

def coord (i : ℤ) : Ar (X F) (X F) i →ₗ[S] Ambient S m n :=
  (table S m n).symm.toLinearMap.comp
    (((slots m n).entries (slots m n) S i).subtype.comp (read (X F) (X F) i))

theorem coord_table (a : Ar (X F) (X F) i) :
    table S m n (coord F i a) = matrix a :=
  (table S m n).apply_symm_apply _

theorem coord_inj (i : ℤ) : Function.Injective (coord F i) := by
  intro a b h
  apply Z2.injective
  rw [← coord_table,← coord_table,h]

variable (k)
theorem coord_mem (a : Ar (X F) (X F) i) : coord F i a ∈ V k i := by
  rw [← table_iff,coord_table]
  exact Z2.grade a

theorem coord_onto (a : Ambient S m n) (h : a ∈ V k i) :
    ∃ x : Ar (X F) (X F) i, coord F i x = a := by
  obtain ⟨x,hx⟩ := Z2.onto (X F) (X F) i ⟨table S m n a,(table_iff k a i).mpr h⟩
  exact ⟨x,(table S m n).injective ((coord_table F x).trans (congrArg Subtype.val hx))⟩

abbrev index := Endk (algebraMap k S) (X F)

def entry (i : ℤ) : (index k F).c.X i →ₗ[k] (data k F).V i where
  toFun x := ⟨coord F i x,coord_mem k F x⟩
  map_add' x y := Subtype.ext (map_add (coord F i) x y)
  map_smul' c x := by
    apply Subtype.ext
    exact ((coord F i).map_smul (algebraMap k S c) (show Ar (X F) (X F) i from x)).trans
      (IsScalarTower.algebraMap_smul S c (coord F i x))

theorem entry_bij (i : ℤ) : Function.Bijective (entry k F i) := by
  refine ⟨fun _ _ h => coord_inj F i (congrArg Subtype.val h),?_⟩
  intro a
  obtain ⟨x,hx⟩ := coord_onto k F a.val a.property
  exact ⟨x,Subtype.ext hx⟩

#print axioms coord_mem
#print axioms entry_bij

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
