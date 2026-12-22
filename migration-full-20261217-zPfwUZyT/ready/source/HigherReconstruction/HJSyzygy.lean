import HigherReconstruction.HJCycle
import HigherReconstruction.HEPair
import HigherReconstruction.GMSummand

/-!
# A regular pair on the surface is a regular pair on both syzygies
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {R M N L P Q : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
variable {V : Type} {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
set_option maxHeartbeats 1400000



open Depth
variable {x y : R}

theorem vectors {n : ℕ} (h : FibreLift.Pair x y R) :
    FibreLift.Pair x y (Fin n → R) := by
  refine ⟨fun a b e => funext fun i => h.first (congrFun e i),?_⟩
  intro a b e
  choose v hv using fun i => h.second (a i) (b i) (congrFun e i)
  exact ⟨v,funext hv⟩

theorem inject_slice (p : Slice R N P M) (g : Cech.Time.Regular x P) :
    Cech.Time.Regular x N := by
  intro a b e
  change x • a = x • b at e
  exact p.inj (g (by dsimp only;rw [←map_smul,←map_smul,e]))

theorem kernel_pair (p : Slice R N P M) (h : FibreLift.Pair x y P)
    (g : Cech.Time.Regular x M) : FibreLift.Pair x y N := by
  refine ⟨inject_slice p h.first,?_⟩
  intro a b e
  obtain ⟨d,hd⟩ := h.second (p.i a) (p.i b) (by rw [←map_smul,←map_smul,e])
  have z : p.p d = 0 := g (by dsimp only;rw [←map_smul,hd,p.zero,smul_zero])
  obtain ⟨c,rfl⟩ := (p.exactness d).mp z
  exact ⟨c,p.inj (by rw [map_smul,hd])⟩

theorem Cycle.depth (p : Cycle R M) (h : FibreLift.Pair x y R) : Weak p.B [y,x] := by
  have a := kernel_pair p.p (vectors h) (inject_slice p.q (vectors h).first)
  refine ⟨⟨trivial,fun z hz => (nil z).mpr ?_⟩,fun z hz => (FibreLift.one_part z).mpr ?_⟩
  · exact a.first (((nil _).mp hz).trans (smul_zero _).symm)
  · obtain ⟨b,hb⟩ := (FibreLift.one_part _).mp hz
    exact a.second _ _ hb.symm

#print axioms vectors
#print axioms kernel_pair
#print axioms Cycle.depth

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay

