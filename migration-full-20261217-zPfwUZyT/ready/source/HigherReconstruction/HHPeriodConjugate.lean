import HigherReconstruction.HHPeriodIsoUnit
import HigherReconstruction.HHPeriodRealized

/-!
# The effect of replacing a module by an isomorphic object

All endomorphism degrees are conjugated by the same degree-zero
isomorphism. In the local geometric situation this also transfers
nonfreeness of the MCM representatives.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {C : Cat.{u} O} {X Y : O}

namespace Iso

def transport (a : C.Iso X Y 0) (i : ℤ) : C.W X X i ≃ C.W Y Y i where
  toFun x := ⟨C.mul (C.mul a.inv x.val) a.hom,
    C.mul_mem' (C.mul_mem a.cog x.property) a.grade (by omega)⟩
  invFun y := ⟨C.mul (C.mul a.hom y.val) a.inv,
    C.mul_mem' (C.mul_mem a.grade y.property) a.cog (by omega)⟩
  left_inv x := by
    apply Subtype.ext
    change C.mul (C.mul a.hom (C.mul (C.mul a.inv x.val) a.hom)) a.inv = _
    simp only [C.assoc,a.left,C.mul_one]
    rw [← C.assoc,a.left,C.one_mul]
  right_inv y := by
    apply Subtype.ext
    change C.mul (C.mul a.inv (C.mul (C.mul a.hom y.val) a.inv)) a.hom = _
    simp only [C.assoc,a.right,C.mul_one]
    rw [← C.assoc,a.right,C.one_mul]

theorem in_thick (a : C.Iso X Y 0) : C.thickOf Y X :=
  (C.thickOf_thick Y).split a.grade a.cog a.left (C.thickOf_self Y)

theorem thick_eq (a : C.Iso X Y 0) : C.thickOf X = C.thickOf Y := by
  have b : C.Iso Y X 0 := by simpa using a.symm
  exact funext fun Z => propext ⟨thick_trans a.in_thick,thick_trans b.in_thick⟩

end Iso

namespace Rep
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsNoetherianRing R] [IsLocalRing R] {ρ : Rep k R O}

omit [IsNoetherianRing R] [IsLocalRing R] in
theorem nf_iso (h : ρ.Takahashi C) (a : C.Iso X Y 0) : ρ.nf X = ρ.nf Y := by
  have b : C.Iso Y X 0 := by simpa using a.symm
  exact Set.Subset.antisymm ((h Y X).mp a.in_thick) ((h X Y).mp b.in_thick)

theorem nonfree_iso (h : ρ.Takahashi C) (a : C.Iso X Y 0) (non : ¬ Module.Free R (ρ.T Y)) :
    ¬ Module.Free R (ρ.T X) := by
  intro f
  have t : IsLocalRing.maximalIdeal R ∉ ρ.nf X := by
    rw [nf,← Support.stable_locus (ρ.freeCover X)]
    exact (ρ.freeCover X).away_maximal.mpr f
  rw [nf_iso h a] at t
  exact t (Support.Cover.closed_nonfree non)

end Rep
end Cat

end HigherReconstruction.Periodic
