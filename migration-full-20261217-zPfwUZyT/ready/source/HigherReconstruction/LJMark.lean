import HigherReconstruction.LJWhole

/-! Read the restriction on genuine cycles of the assembled dg algebra.
The full, not merely diagonal, transfer map is required to project to
the given cohomology basis at every object pair. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap HHBarMap.DGSide
open HHPrimitive HHPrimitive.COS HHPrimitive.Anchor HHPrimitive.Anchor.Local
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical
universe u v
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
    (S : ShiftRows D E T)

variable {S} {M : Ops k S.labels.Label}
namespace Projection
variable (F : Projection S M) (i : Slot.{u})
local notation "A" => (D.dg.atLabel (S.labels.obj i))

theorem unary_cut (v : Letters k (Cut S i)) :
    Corner.letters S.matrixIncidence i (unary (F.cut i) v) =
      unary F.f (Corner.letters (inc S) i v) := by
  have eq : (Corner.letters S.matrixIncidence i).comp (unary (F.cut i)) =
      (unary F.f).comp (Corner.letters (inc S) i) := by
    apply Finsupp.lhom_ext
    intro a r
    rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by simp,
      map_smul,map_smul,LinearMap.comp_apply,LinearMap.comp_apply,unary_single,F.cut_literal]
    rw [Corner.letters,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,unary_single]
    rfl
  exact LinearMap.congr_fun eq v

theorem indexed (n : ℤ) (z : cycles (Ch S i i) n) :
    unary (F.cut i) (narrow S i n z.val) =
      S.cornerRow i n (DiagonalClasses.cls (Ch S i i) n z) := by
  apply Corner.letters_inj S.matrixIncidence i
  rw [F.unary_cut,narrow_whole,F.read]
  exact (S.corner_whole i n _).symm.trans
    (Finsupp.embDomain_eq_mapDomain ⟨Subtype.val,Subtype.val_injective⟩ _)

theorem cut_read (n : ℤ) (z : Cy (S.liveEnd i) n) :
    unary (F.cut i) ((chart S i).r.symm z.val) =
      (S.endMark i).symm (DFinsupp.single n
        ((At.boundaries (S.liveEnd i).val.W (S.liveEnd i).val.d n).mkQ z)) := by
  obtain ⟨a,ha⟩ := z.property.1
  have h : Assemble.d A z.val = 0 := z.property.2
  rw [← ha,Assemble.d_put,← map_zero (Assemble.put A (n+1))] at h
  let x : cycles (Ch S i i) n := ⟨a,Assemble.put_inj A _ h⟩
  have e : Assemble.onCycle A n x = z := Subtype.ext ha
  rw [← e]
  change unary (F.cut i) ((chart S i).r.symm (Assemble.put A n x.val)) =
    (S.endMark i).symm (DFinsupp.single n
      (Periodic.cls (Assemble.dg A) n (Assemble.onCycle A n x)))
  rw [chart_put,F.indexed,← Assemble.grade_class,← S.corner_mark,LinearEquiv.symm_apply_apply]
  rfl

def down (obj : Objectwise S.matrixIncidence S.labels.degree S.unitLabel M) :
    PlusDown (chart S i) (S.endFrame i M) :=
  ⟨F.cut i,F.cut_strict i,F.cut_grade i,F.cut_chain i obj,F.cut_read i⟩

theorem same (obj : Objectwise S.matrixIncidence S.labels.degree S.unitLabel M)
    (w : List (Cut S i)) :
    Corner.letters S.matrixIncidence i ((F.down i obj).f w) =
      F.f (w.map Subtype.val) := F.cut_literal i w

#print axioms unary_cut
#print axioms indexed
#print axioms cut_read
#print axioms down
#print axioms same
end Projection
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
