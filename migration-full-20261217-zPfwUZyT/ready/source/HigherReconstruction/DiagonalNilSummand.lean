import HigherReconstruction.DiagonalNilScalar
import HigherReconstruction.DiagonalMoritaSplit
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


namespace Table
variable {T : Table.{u,v,w} k S} {x y : S}

theorem Center.split_zero (z : T.Center) (h : T.Split x y)
    (hy : z.val y = 0) : z.val x = 0 := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨a,rfl⟩ := (exacts _ _).mkQ_surjective a
  obtain ⟨b,rfl⟩ := (exacts _ _).mkQ_surjective b
  rw [← (unitH (z.val x)).1,← e,T.reassocH (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
    ← z.natural,hy]
  change T.comp (zero_add 0) (degreeZero b) (T.comp (add_zero 0) 0 (degreeZero a)) = _
  rw [← preH,map_zero,← postH,map_zero]

#print axioms Center.split_zero
end Table

variable {A : Type v} [CommRing A] {p : Periodic A} (φ : k →+* A)
    {U V : Probe A p} {r : A}

theorem summand_null (e : (pair φ V U).Split false true) (h : Nonempty (Kills U.obj r)) :
    Nonempty (Kills V.obj r) := by
  let P : Probe A p → Prop := fun _ => True
  let x : Subtype P := ⟨V,trivial⟩
  let y : Subtype P := ⟨U,trivial⟩
  have q : (framed φ P).dg.Split x y := e
  exact (kills_iff φ P r x).mp ((scalar φ P r).split_zero q ((kills_iff φ P r y).mpr h))

#print axioms summand_null
end HigherReconstruction.PointRecovery.Morita
end
