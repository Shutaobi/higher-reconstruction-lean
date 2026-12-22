import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkRecursion

/-! Exact offsets and output indices for the first disjoint
front/following fork on the actual marked graph. Front removes
the leading κ letter; following combines the next two, the
mixed and right letters. Neither branch is a terminal face. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Y Z : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphDisjointFrontFollowing_indices31
    (a : ((G).hom (.inl ()) (.inl ())).X p)
    (b : ((G).hom (.inr Y) (.inl ())).X q)
    (c : ((G).hom (.inr X) (.inr Y)).X t)
    (w : Table.Walk (G) (.inr Z) (.inr X))
    (h : (Table.Walk.cons (L:=(G)) a (.cons b (.cons c w))).deg+r+2=n) :
    let V : Table.Walk (G) (.inl ()) (.inl ()) :=
      Table.Walk.nil (L:=(G)) (Sum.inl ())
    let A := V.append (.cons a (Table.Walk.nil (L:=(G)) (Sum.inl ())))
    let bc : ((G).hom (.inr X) (.inl ())).X (q+t) :=
      (G).m (a:=.inr X) (b:=.inr Y) (c:=.inl ()) rfl b c
    let W : Table.Walk (G) (.inr Z) (.inl ()) := .cons bc w
    let j : ℤ := (Table.Walk.cons (L:=(G)) b (.cons c w)).deg+r+1
    ((r+1)*(p-1)+(V.deg+r+(q-1)))+1 =
        (A.deg+(r+1)+(q-1))+r*(p-1) ∧
      W.deg+r=j ∧ p+j=n ∧ (Table.Walk.cons (L:=(G)) a W).deg+r+1=n := by
  intro V A bc W j
  have h₀ : p-1+(q-1+(t-1+w.deg))+r+2=n := by
    simpa only [deg_cons] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [A,V,deg_append,deg_cons,deg_nil,zero_add,add_zero]
    ring
  · simp only [W,j,deg_cons]
    omega
  · simp only [j,deg_cons]
    omega
  · simp only [W,deg_cons]
    omega

#print axioms originalResidueGraphDisjointFrontFollowing_indices31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
