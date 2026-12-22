import HigherReconstruction.DiagonalBRTVActualOriginalResidueDisjointFrontFollowingValues31

/-! Cancellation of the two disjoint front/following summands
on the same actual κ,mixed,right word. This consumes the
existing literal word index and value reads, not the full scan. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Y Z : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphDisjointFrontFollowing_cancel31
    (f : TermsAt (G) r)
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
    let I := originalResidueGraphDisjointFrontFollowing_indices31 S (r:=r) (n:=n) a b c w h
    let M : ((G).hom (.inr Z) (.inl ())).X j →ₗ[k] ((G).hom (.inr Z) (.inl ())).X n :=
      (G).m (a:=.inr Z) (b:=.inl ()) (c:=.inl ()) I.2.2.1 a
    twist ((r+1)*(p-1))
        (M (following f (n:=j) V b (.cons c w)
          (by simp only [V,j,deg_nil,deg_cons,zero_add]))) +
      twist (A.deg+(r+1)+(q-1)) (Table.Walk.front f (n:=n) (.cons a W) I.2.2.2) = 0 := by
  intro V A bc W j I M
  let z : ((G).hom (.inr Z) (.inl ())).X n := M (f W I.2.1)
  let e₁ : ℤ := (r+1)*(p-1)
  let i₁ : ℤ := V.deg+r+(q-1)
  let e₂ : ℤ := A.deg+(r+1)+(q-1)
  let i₂ : ℤ := r*(p-1)
  have hGap : e₂+i₂=(e₁+i₁)+1 := I.1.symm
  have combine (l s : ℤ) (x : ((G).hom (.inr Z) (.inl ())).X n) :
      twist l (twist s x) = twist (l+s) x := by
    unfold twist
    split <;> split <;> split <;> first | omega | rw [neg_neg] | rfl
  have hv := originalResidueGraphDisjointFrontFollowing_values31 S (n:=n) f a b c w h
  have hNeg : twist e₂ (twist i₂ z) = -twist (e₁+i₁) z :=
    (combine e₂ i₂ z).trans
      ((congrArg (fun m : ℤ => twist m z) hGap).trans (twist_succ (e₁+i₁) z))
  calc
    _ = twist e₁ (twist i₁ z) + twist e₂ (twist i₂ z) :=
      congrArg₂ (fun U V : ((G).hom (.inr Z) (.inl ())).X n => U+V) hv.1 hv.2
    _ = twist (e₁+i₁) z + (-twist (e₁+i₁) z) :=
      congrArg₂ (fun U V : ((G).hom (.inr Z) (.inl ())).X n => U+V) (combine e₁ i₁ z) hNeg
    _ = 0 := add_neg_cancel _

#print axioms originalResidueGraphDisjointFrontFollowing_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
