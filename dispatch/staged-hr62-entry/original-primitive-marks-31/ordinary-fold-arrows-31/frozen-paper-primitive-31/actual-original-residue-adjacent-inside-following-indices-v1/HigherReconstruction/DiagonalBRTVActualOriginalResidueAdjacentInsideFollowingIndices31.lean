import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkRecursion

/-! The selected adjacent inside/following overlap at the κ,
mixed pair of the original κ,mixed,right word. These are just
the three original unsigned twist exponents and the degrees of
their native faces; each actual inside supplies a separate minus. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Y Z : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphAdjacentInsideFollowing_indices31
    (v : Table.Walk (G) (.inl ()) (.inl ()))
    (a : ((G).hom (.inl ()) (.inl ())).X p)
    (b : ((G).hom (.inr Y) (.inl ())).X q)
    (c : ((G).hom (.inr X) (.inr Y)).X t)
    (w : Table.Walk (G) (.inr Z) (.inr X))
    (h : (v.append (Table.Walk.cons (L:=(G)) a (.cons b (.cons c w)))).deg+r+2=n) :
    let W := Table.Walk.cons (L:=(G)) c w
    let P := v.append (.cons a (Table.Walk.nil (L:=(G)) (Sum.inl ())))
    let s₀ := (v.deg+(r+1)+(p-1))+(v.deg+r)
    let s₁ := (v.deg+(r+1))+(v.deg+r+((p+1)-1))
    let s₂ := (P.deg+(r+1))+(v.deg+r+(p-1))
    s₁=s₀+1 ∧ s₂+1=s₀+p ∧
      v.deg+((p+q)-1+W.deg)+r+1=n ∧
      v.deg+((p+1)-1+(q-1+W.deg))+r+1=n ∧
      v.deg+(p-1+((q+1)-1+W.deg))+r+1=n ∧
      v.deg+(((p+q)+1)-1+W.deg)+r=n := by
  intro W P s₀ s₁ s₂
  have h₀ : v.deg+(p-1+(q-1+W.deg))+r+2=n := by
    simpa only [W,deg_append,deg_cons] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s₁,s₀]
    omega
  · dsimp only [s₂,s₀,P]
    rw [deg_append,deg_cons,deg_nil]
    omega
  · omega
  · omega
  · omega
  · omega

#print axioms originalResidueGraphAdjacentInsideFollowing_indices31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
