import HigherReconstruction.DiagonalNilCenter
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


namespace Embedding
variable (F : L.Embedding M) (z : M.Center)

theorem powers (i : S) (n : ℕ) :
    F.mapH i i (((F.restrictCenter z).power n).val i) = (z.power n).val (F.obj i) := by
  induction n with
  | zero => exact F.arrow.identity i
  | succ n ih =>
    rw [Center.power,Center.power]
    exact (F.mapH_mul _ _).trans (congrArg₂ _ ih (F.on_image z i))

theorem preservesNil (i : S) (h : IsNilpotent (z.asRing (F.obj i))) :
    IsNilpotent ((F.restrictCenter z).asRing i) := by
  obtain ⟨n,hn⟩ := (Center.nil_iff _ _).mp h
  refine (Center.nil_iff _ _).mpr ⟨n, (F.mapH i i).injective ?_⟩
  rw [F.powers,hn,map_zero]

#print axioms powers
#print axioms preservesNil
end Embedding
end Table
end HigherReconstruction.PointRecovery.Morita
end
