import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkRawTerms31
import HigherReconstruction.DiagonalWalkRecursion

/-! The two actual following reads after differentiating one
letter of the mixed/right pair. This is independent of the
inside read of the collapsed pair. Both output coefficients
use the same source-action slot in degree (q+t)+1. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Y Z : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphMixedRightFollowingAlternatives31
    (f : multilinearTerms31 (G) r)
    (a : ((G).hom (.inl ()) (.inl ())).X p)
    (b : ((G).hom (.inr Y) (.inl ())).X q)
    (c : ((G).hom (.inr X) (.inr Y)).X t)
    (w : Table.Walk (G) (.inr Z) (.inr X))
    (h : (Table.Walk.cons (L:=(G)) a (.cons b (.cons c w))).deg+r+2=n) :
    let V : Table.Walk (G) (.inl ()) (.inl ()) :=
      Table.Walk.nil (L:=(G)) (Sum.inl ())
    let A := V.append (.cons a (Table.Walk.nil (L:=(G)) (Sum.inl ())))
    let P := A.append (.cons b (Table.Walk.nil (L:=(G)) (Sum.inr Y)))
    let F : TermsAt (G) r := rawCoeff31 f.val
    let db := ((G).hom (.inr Y) (.inl ())).d q b
    let dc := ((G).hom (.inr X) (.inr Y)).d t c
    let x : ((G).hom (.inr X) (.inl ())).X ((q+t)+1) :=
      (G).m (a:=.inr X) (b:=.inr Y) (c:=.inl ())
        (show (q+1)+t=(q+t)+1 by omega) db c
    let y : ((G).hom (.inr X) (.inl ())).X ((q+t)+1) :=
      (G).m (a:=.inr X) (b:=.inr Y) (c:=.inl ())
        (show q+(t+1)=(q+t)+1 by omega) b dc
    let I : A.deg+((q+1)-1+(t-1+w.deg))+r+1=n ∧
      A.deg+(q-1+((t+1)-1+w.deg))+r+1=n ∧
      A.deg+(((q+t)+1)-1+w.deg)+r=n := by
        have h₀ : p-1+(q-1+(t-1+w.deg))+r+2=n := by simpa only [deg_cons] using h
        refine ⟨?_, ?_, ?_⟩ <;>
          simp only [A,V,deg_append,deg_cons,deg_nil,zero_add,add_zero] <;> omega
    (-twist (A.deg+(r+1)) (following F (n:=n) A db (.cons c w) I.1)) =
      -twist (A.deg+(r+1)) (twist (A.deg+r+((q+1)-1)) (Slot F A w I.2.2 x)) ∧
    (-twist (P.deg+(r+1)) (following F (n:=n) A b (.cons dc w) I.2.1)) =
      -twist (P.deg+(r+1)) (twist (A.deg+r+(q-1)) (Slot F A w I.2.2 y)) := by
  intro V A P F db dc x y I
  have hX : A.deg+(((q+1)+t)-1+w.deg)+r=n := by
    have hx := I.1
    omega
  have hY : A.deg+((q+(t+1))-1+w.deg)+r=n := by
    have hy := I.2.1
    omega
  have moveX (j : ℤ) (e : (q+1)+t=j) (hj : A.deg+(j-1+w.deg)+r=n) :
      Slot F A w hX ((G).m (a:=.inr X) (b:=.inr Y) (c:=.inl ()) rfl db c) =
        Slot F A w hj ((G).m (a:=.inr X) (b:=.inr Y) (c:=.inl ()) e db c) := by
    subst j
    rfl
  have moveY (j : ℤ) (e : q+(t+1)=j) (hj : A.deg+(j-1+w.deg)+r=n) :
      Slot F A w hY ((G).m (a:=.inr X) (b:=.inr Y) (c:=.inl ()) rfl b dc) =
        Slot F A w hj ((G).m (a:=.inr X) (b:=.inr Y) (c:=.inl ()) e b dc) := by
    subst j
    rfl
  have hReadX : following F (n:=n) A db (.cons c w) I.1 =
      twist (A.deg+r+((q+1)-1)) (Slot F A w I.2.2 x) :=
    (following_cons (n:=n) F A db c w I.1).trans
      (congrArg (twist (A.deg+r+((q+1)-1))) (moveX ((q+t)+1) (by omega) I.2.2))
  have hReadY : following F (n:=n) A b (.cons dc w) I.2.1 =
      twist (A.deg+r+(q-1)) (Slot F A w I.2.2 y) :=
    (following_cons (n:=n) F A b dc w I.2.1).trans
      (congrArg (twist (A.deg+r+(q-1))) (moveY ((q+t)+1) (by omega) I.2.2))
  exact ⟨congrArg (fun u₀ => -twist (A.deg+(r+1)) u₀) hReadX,
    congrArg (fun u₀ => -twist (P.deg+(r+1)) u₀) hReadY⟩

#print axioms originalResidueGraphMixedRightFollowingAlternatives31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
