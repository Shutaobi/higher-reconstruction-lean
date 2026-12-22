import HigherReconstruction.HHBarCharGaugeDifferential

/-! Quasi-isomorphism and a chain-level right-module retraction.
The contraction is used only on the kernel of augmentation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Gauge
variable {D : RawDG k g} {x y : L k A} {s : ℤ}
set_option maxHeartbeats 800000

variable {W : Prism.Odd D} {E : StrictUnit D} {t : k}

open DiagonalTower
variable (W : Prism.Odd D) (t : k)

variable [CharZero k]
theorem onto (E : StrictUnit D) : Cover (projection W t) := by
  constructor
  · intro n a
    exact ⟨⟨_,section_mem D E (in_coord.mp a.property)⟩,Subtype.ext (E.section_aug a.val)⟩
  · intro n x hd hp
    have hx : twistedBar W t x.val = 0 := congrArg Subtype.val hd
    have ha : aug D x.val = 0 := congrArg Subtype.val hp
    have h := rear_grade E x.property
    rw [add_sub_cancel_right] at h
    refine ⟨⟨_,h⟩,Subtype.ext ?_,Subtype.ext ?_⟩
    · have c := twist_contract E W t x.property
      rw [hx,show rear E 0 = 0 by simp [rear],add_zero,ha,tailUnit,map_zero,zero_mul,sub_zero] at c
      exact c
    · change aug D (rear E x.val) = 0
      rw [rear,gamma_piece x.property,smul_mul_assoc,map_neg,map_smul,aug,
        LinearMap.neg_apply,LinearMap.comp_apply,D.project_long (atLeast_mul x.property.1 (atLeast_letter _)),
        map_zero,neg_zero,smul_zero,neg_zero]

theorem projection_quasi (E : StrictUnit D) : Quasi (projection W t) := (onto W t E).quasi

variable {W t} (J : Lift W E t)
def Lift.sectionChain : Chain (regular W t) (resolution W t) where
  app p := (J.sectionMap.comp (coord k g p).subtype).codRestrict (piece k g p)
    (fun a => J.section_grade (in_coord.mp a.property))
  comm _ a := Subtype.ext (J.chain_map a.val)

theorem Lift.split_chain (n : ℤ) (a : (regular W t).X n) :
    (projection W t).app n (J.sectionChain.app n a) = a :=
  Subtype.ext (J.split a.val)

omit [CharZero k] in
theorem projection_right (a : L k A) {v : V k A} (h : v ∈ AtLeast k A 2) :
    aug D (right D (θ g 1 a) v) = D.mul (aug D v) a :=
  (aug_compatible D a v h).2

#print axioms projection_quasi
#print axioms Lift.split_chain
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
