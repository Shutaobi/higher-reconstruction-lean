import HigherReconstruction.GRCoker

/-!
# Nonzero reduced potential forces t-regularity on the original M
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    {m n p : ℕ} {f : S}
set_option maxHeartbeats 1000000



open FiniteQuotient.Recognition.Periodic

namespace Disk
variable (D : Disk K S T) (F : MF S f m n)
    {M : Type u} [AddCommGroup M] [Module S M]
    (e : Slice S (Fin m → S) (Fin n → S) M)


theorem onModule_inj (first : F.d₁ = e.i)
    (regular : Function.Injective (D.φ f * ·)) :
    Function.Injective (fun x : M => D.t • x) := by
  have ht (x : M) (hx : D.t • x = 0) : x = 0 := by
    obtain ⟨y,rfl⟩ := e.onto x
    rw [←map_smul] at hx
    obtain ⟨v,hv⟩ := (e.exactness _).mp hx
    have h : D.onFree m v = 0 := by
      apply (D.reduce F).d₁_inj regular
      rw [map_zero,reduce_d₁_apply,first,hv,onFree_smul,D.kill,zero_smul]
    obtain ⟨u,hu⟩ := (D.onFree_ker m v).mp h
    have h' : e.i u = y := D.onFree_inj n (by
      change D.t • e.i u = D.t • y
      rw [←map_smul,hu,hv])
    rw [←h',e.zero]
  exact fun x y h => sub_eq_zero.mp (ht (x-y) (by rw [smul_sub,sub_eq_zero]; exact h))

#print axioms onModule_inj

end Disk
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

