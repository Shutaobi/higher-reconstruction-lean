import HigherReconstruction.KHBase

/-! Integer grades are exactly diagonal or off-diagonal blocks. Both directions are explicit. -/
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
abbrev slots (m n : ℕ) := FiniteMF.basisShape (Fin n) (Fin m)

theorem even_slots (e : i%2=0) (x : Mat S m n) :
    x ∈ (slots m n).entries (slots m n) S i ↔
      x.toBlocks₁₂ = 0 ∧ x.toBlocks₂₁ = 0 := by
  rw [Shape.parity]
  constructor
  · intro h
    exact ⟨Matrix.ext fun a b => h (Sum.inl a) (Sum.inr b)
      (by change (i+0)%2 ≠ 1%2; omega), Matrix.ext fun a b => h (Sum.inr a) (Sum.inl b)
      (by change (i+1)%2 ≠ 0%2; omega)⟩
  · rintro ⟨h,g⟩ (a|a) (b|b) t
    · change (i+0)%2 ≠ 0%2 at t; omega
    · exact congrFun (congrFun h a) b
    · exact congrFun (congrFun g a) b
    · change (i+1)%2 ≠ 1%2 at t; omega

theorem odd_slots (e : i%2=1) (x : Mat S m n) :
    x ∈ (slots m n).entries (slots m n) S i ↔
      x.toBlocks₁₁ = 0 ∧ x.toBlocks₂₂ = 0 := by
  rw [Shape.parity]
  constructor
  · intro h
    exact ⟨Matrix.ext fun a b => h (Sum.inl a) (Sum.inl b)
      (by change (i+0)%2 ≠ 0%2; omega), Matrix.ext fun a b => h (Sum.inr a) (Sum.inr b)
      (by change (i+1)%2 ≠ 1%2; omega)⟩
  · rintro ⟨h,g⟩ (a|a) (b|b) t
    · exact congrFun (congrFun h a) b
    · change (i+0)%2 ≠ 1%2 at t; omega
    · change (i+1)%2 ≠ 0%2 at t; omega
    · exact congrFun (congrFun g a) b

variable (k)
theorem even_table (a : E S m n) :
    table S m n (β k a) = Matrix.fromBlocks
      (LinearMap.toMatrix (basis S n) (basis S n) a.1) 0 0
      (LinearMap.toMatrix (basis S m) (basis S m) a.2) := by
  change table S m n (pack (a,0)) = _
  rw [table_pack,Prod.fst_zero,Prod.snd_zero,map_zero,map_zero]

theorem odd_table (b : U S m n) :
    table S m n (γ k b) = Matrix.fromBlocks 0
      (LinearMap.toMatrix (basis S m) (basis S n) b.2)
      (LinearMap.toMatrix (basis S n) (basis S m) b.1) 0 := by
  change table S m n (pack (0,b)) = _
  rw [table_pack,Prod.fst_zero,Prod.snd_zero,map_zero,map_zero]

#print axioms even_slots
#print axioms odd_slots
#print axioms even_table
#print axioms odd_table

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
