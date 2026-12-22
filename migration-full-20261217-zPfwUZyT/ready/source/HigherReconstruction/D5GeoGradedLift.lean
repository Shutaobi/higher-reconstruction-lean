import HigherReconstruction.D5GeoGradedMultiply
import HigherReconstruction.D5GeoPeriodParity

/-! Lift any parity-preserving isomorphism of the two actual folded
quotients to all integer degrees and identify the chosen periods. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide
  HigherReconstruction.Periodic HigherReconstruction.BarCoderivation
universe u
variable {K : Type u} [Field K] {A L L' : AlgebraDG K}

set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 720000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

structure Lift (p : Period L) (q : Period L') where
  F : p.Target ≃ₐ[K] q.Target
  even : ∀ z, F z ∈ q.G 0 ↔ z ∈ p.G 0
  odd : ∀ z, F z ∈ q.G 1 ↔ z ∈ p.G 1

namespace Lift
variable {p : Period L} {q : Period L'} (f : Lift p q)

theorem parity (i : ℤ) (z : p.Target) :
    f.F z ∈ q.G (i%2) ↔ z ∈ p.G (i%2) := by
  rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with h|h
  · rw [h]; exact f.even z
  · rw [h]; exact f.odd z

def transfer (i : ℤ) : p.G (i%2) ≃ₗ[K] q.G (i%2) where
  toFun a := ⟨f.F a,(f.parity i a).mpr a.property⟩
  invFun b := ⟨f.F.symm b,(f.parity i _).mp (by rw [AlgEquiv.apply_symm_apply]; exact b.property)⟩
  left_inv _ := Subtype.ext (AlgEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (AlgEquiv.apply_symm_apply _ _)
  map_add' a b := Subtype.ext (map_add f.F a.val b.val)
  map_smul' c a := Subtype.ext (map_smul f.F c a.val)

def deg (i : ℤ) : H L i ≃ₗ[K] H L' i :=
  ((p.project i).trans (f.transfer i)).trans (q.project i).symm

theorem commutes (i : ℤ) (x : H L i) :
    q.π i (f.deg i x) = f.F (p.π i x) :=
  congrArg Subtype.val ((q.project i).apply_symm_apply (f.transfer i (p.project i x)))

theorem period : f.deg 2 (cls L 2 p.x) = cls L' 2 q.x := by
  apply q.π_injective
  rw [commutes]
  change f.F (p.fold p.U) = q.fold q.U
  rw [p.fold_period,q.fold_period,map_one]

theorem inverse_period : f.deg (-2) (cls L (-2) p.y) = cls L' (-2) q.y := by
  apply q.π_injective
  rw [commutes]
  change f.F (p.fold p.V) = q.fold q.V
  rw [p.fold_inverse,q.fold_inverse,map_one]

theorem product {i j n : ℤ} (x : H L i) (y : H L j) (e : i+j=n) :
    f.deg n (multiply x y e) = multiply (f.deg i x) (f.deg j y) e := by
  apply q.π_injective
  have h {D : AlgebraDG K} (r : Period D) (a : H D i) (b : H D j) :
      r.π n (multiply a b e) = r.π i a * r.π j b := by
    rw [Period.π_apply,embeds,map_mul]
    rfl
  rw [commutes,h,h,commutes,commutes,map_mul]

def graded : Graded L L' where
  g := f.deg
  one := by
    apply q.π_injective
    rw [commutes,p.π_apply,q.π_apply,embed_unit,embed_unit,map_one,map_one,map_one]
  mul := f.product

theorem unique {i : ℤ} (g : H L i → H L' i)
    (hg : ∀ x, q.π i (g x) = f.F (p.π i x)) : g = f.deg i := by
  funext x
  exact q.π_injective i ((hg x).trans (f.commutes i x).symm)

end Lift

end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
