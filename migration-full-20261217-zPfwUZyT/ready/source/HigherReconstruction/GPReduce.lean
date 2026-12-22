import HigherReconstruction.GPHom

/-!
# The literal specialized matrices still factor the specialized potential
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    {m n p : ℕ} {f : S}
set_option maxHeartbeats 1000000



namespace Disk
variable (D : Disk K S T)

def reduce (F : MF S f m n) : MF T (D.φ f) m n where
  d₀ := D.onHom n m F.d₀
  d₁ := D.onHom m n F.d₁
  d₀₁ x := by
    obtain ⟨y,rfl⟩ := D.onFree_onto m x
    rw [onHom_apply,onHom_apply,F.d₀₁,onFree_smul]
  d₁₀ x := by
    obtain ⟨y,rfl⟩ := D.onFree_onto n x
    rw [onHom_apply,onHom_apply,F.d₁₀,onFree_smul]

theorem reduce_d₀ (F : MF S f m n) : (D.reduce F).d₀ = D.onHom n m F.d₀ := rfl
theorem reduce_d₁ (F : MF S f m n) : (D.reduce F).d₁ = D.onHom m n F.d₁ := rfl

theorem reduce_d₀_apply (F : MF S f m n) (v : Fin n → S) :
    (D.reduce F).d₀ (D.onFree n v) = D.onFree m (F.d₀ v) := D.onHom_apply n m _ v
theorem reduce_d₁_apply (F : MF S f m n) (v : Fin m → S) :
    (D.reduce F).d₁ (D.onFree m v) = D.onFree n (F.d₁ v) := D.onHom_apply m n _ v

#print axioms reduce
#print axioms reduce_d₁_apply

end Disk

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

