import HigherReconstruction.D5GeoPeriodParity
import HigherReconstruction.D5GeoFold

/-! The ordinary marking H⁰≃R supplies the even embedding in the
actual quotient. Neither a parity splitting nor a product comparison
is assumed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide
  HigherReconstruction.Periodic HigherReconstruction.BarCoderivation
universe u
variable {K : Type u} [Field K] {A L L' : AlgebraDG K}

variable {R S : Type u} [Ring R] [Algebra K R] [Ring S] [Algebra K S]

structure Mark (L : AlgebraDG K) (R : Type u) [Ring R] [Algebra K R] where
  label : H L 0 ≃ₗ[K] R
  one : label (cls L 0 (unitCy L)) = 1
  mul : ∀ a b : Cy L 0, label (cls L 0 (product a b rfl)) = label (cls L 0 a)*label (cls L 0 b)

namespace Period
variable (p : Period L) (m : Mark L R)
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 720000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule


theorem π_one : p.π 0 (cls L 0 (unitCy L)) = 1 := by rw [π_apply,embed_unit,map_one]

def ordinary : R →ₐ[K] p.Target where
  toFun x := p.π 0 (m.label.symm x)
  map_zero' := by rw [map_zero,map_zero]
  map_add' _ _ := by rw [map_add,map_add]
  map_one' := by
    change p.π 0 (m.label.symm 1) = _
    rw [← m.one,LinearEquiv.symm_apply_apply,π_one]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := m.label.surjective a
    obtain ⟨y,rfl⟩ := m.label.surjective b
    obtain ⟨r,rfl⟩ := cls_surj L 0 x
    obtain ⟨s,rfl⟩ := cls_surj L 0 y
    rw [← m.mul,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    exact p.π_product r s rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,map_smul,map_smul,← m.one,
      LinearEquiv.symm_apply_apply,π_one]

theorem ordinary_apply (x : R) : p.ordinary m x = p.π 0 (m.label.symm x) := rfl

theorem ordinary_injective : Function.Injective (p.ordinary m) :=
  (p.π_injective 0).comp m.label.symm.injective

theorem ordinary_image (a : p.Target) : a ∈ p.G 0 ↔ ∃ x, p.ordinary m x = a := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨m.label x,by rw [ordinary_apply,LinearEquiv.symm_apply_apply]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨m.label.symm x,rfl⟩

def folded : Odd.Fold K R p.Target where
  i := p.ordinary m
  inj := p.ordinary_injective m
  B := p.G 1
  split z := by
    obtain ⟨x,hx,y,hy,e⟩ := p.split z
    obtain ⟨a,rfl⟩ := (p.ordinary_image m x).mp hx
    exact ⟨a,y,hy,e⟩
  disjoint a h := p.ordinary_injective m
    ((p.separated _ ((p.ordinary_image m _).mpr ⟨a,rfl⟩) h).trans (map_zero _).symm)
  left := by
    intro a b hb
    exact p.G_multiply ((p.ordinary_image m _).mpr ⟨a,rfl⟩) hb rfl
  right := by
    intro b hb a
    exact p.G_multiply hb ((p.ordinary_image m _).mpr ⟨a,rfl⟩) rfl
  pair := by
    intro b c hb hc
    apply (p.ordinary_image m _).mp
    rw [← p.periodic 0]
    exact p.G_multiply hb hc rfl

theorem folded_label (x : H L 0) : (p.folded m).i (m.label x) = p.π 0 x := by
  change p.ordinary m (m.label x) = p.π 0 x
  rw [ordinary_apply,LinearEquiv.symm_apply_apply]

theorem folded_odd (x : p.Target) : x ∈ (p.folded m).B ↔ x ∈ p.G 1 := Iff.rfl


end Period

end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
