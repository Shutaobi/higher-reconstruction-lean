import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkRecursion

/-! The terminal κ,κ,mixed fork on the original marked graph.
The following after forming bc now has an empty tail. In the
other order the inner final face has a κ endomorphism output,
then the outer last action multiplies by the actual mixed c. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphKappaKappaMixedTerminalFinalFork_cancel31
    (f : TermsAt (G) r) (v : Table.Walk (G) (.inl ()) (.inl ()))
    (a : ((G).hom (.inl ()) (.inl ())).X p)
    (b : ((G).hom (.inl ()) (.inl ())).X q)
    (c : ((G).hom (.inr X) (.inl ())).X t)
    (h : v.deg+(p-1+(q-1+(t-1+0)))+r+2=n) :
    let P : Table.Walk (G) (.inl ()) (.inl ()) :=
      v.append (.cons a (Table.Walk.nil (L:=(G)) (Sum.inl ())))
    let Q : Table.Walk (G) (.inl ()) (.inl ()) :=
      P.append (.cons b (Table.Walk.nil (L:=(G)) (Sum.inl ())))
    let j : ℤ := (P.deg+r)+q
    twist (P.deg+(r+1)+(q-1))
        (following f (p:=q+t) (n:=n) P
          ((G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) rfl b c)
          (Table.Walk.nil (L:=(G)) (Sum.inr X))
          (by simp only [P,deg_append,deg_cons,deg_nil,add_zero]; omega)) +
      (-twist (Q.deg+(r+1))
        ((G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ())
          (show j+t=n by simp only [j,P,deg_append,deg_cons,deg_nil,add_zero]; omega)
          (finalFace f (p:=q) (n:=j) P b (by dsimp only [j]; omega)) c)) = 0 := by
  intro P Q j
  have hOut : j+t=n := by
    simp only [j,P,deg_append,deg_cons,deg_nil,add_zero]
    omega
  have hTotal : (P.deg+r)+(q+t)=n := by
    dsimp only [j] at hOut
    omega
  let a₀ : ((G).hom (.inl ()) (.inl ())).X (P.deg+r) := f P rfl
  let bc : ((G).hom (.inr X) (.inl ())).X (q+t) :=
    (G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) rfl b c
  let fb : ((G).hom (.inl ()) (.inl ())).X j :=
    (G).m (a:=.inl ()) (b:=.inl ()) (c:=.inl ()) rfl a₀ b
  let fbc : ((G).hom (.inr X) (.inl ())).X n :=
    (G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) hTotal a₀ bc
  let rightM : ((G).hom (.inl ()) (.inl ())).X j →ₗ[k] ((G).hom (.inr X) (.inl ())).X n :=
    ((G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) hOut).flip c
  have hAssoc : rightM fb = fbc :=
    (G).assoc (a:=.inr X) (b:=.inl ()) (c:=.inl ()) (d:=.inl ()) rfl hOut a₀ b c
  let i : ℤ := P.deg+r
  let jA : ℤ := P.deg+(r+1)+(q-1)
  let jB : ℤ := Q.deg+(r+1)
  have hExp : jB=jA := by
    dsimp only [jB,jA,Q]
    rw [deg_append,deg_cons,deg_nil]
    omega
  have hMap : rightM (-twist i fb) = -twist i (rightM fb) :=
    (map_neg rightM (twist i fb)).trans
      (congrArg (fun z : ((G).hom (.inr X) (.inl ())).X n => -z) (twist_map rightM i fb))
  rw [following_nil]
  unfold finalFace
  change twist jA (-twist i fbc) + (-twist jB (rightM (-twist i fb))) = 0
  rw [hMap,hAssoc,hExp,add_neg_cancel]

#print axioms originalResidueGraphKappaKappaMixedTerminalFinalFork_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
