import HigherReconstruction.DiagonalBRTVActualOriginalResidueDisjointFrontFollowingIndices31
import HigherReconstruction.DiagonalWalkLinear

/-! The two original disjoint front/following paths read the same
right-action coefficient on the actual shortened word. Both
original outer offsets are retained here; this is not a claim
about a scan sum or a reproof of d². -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Y Z : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphDisjointFrontFollowing_values31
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
    let z : ((G).hom (.inr Z) (.inl ())).X j := f W I.2.1
    twist ((r+1)*(p-1))
        (M (following f (n:=j) V b (.cons c w)
          (by simp only [V,j,deg_nil,deg_cons,zero_add]))) =
      twist ((r+1)*(p-1)) (twist (V.deg+r+(q-1)) (M z)) ∧
    twist (A.deg+(r+1)+(q-1)) (Table.Walk.front f (n:=n) (.cons a W) I.2.2.2) =
      twist (A.deg+(r+1)+(q-1)) (twist (r*(p-1)) (M z)) := by
  intro V A bc W j I M z
  have hIn : V.deg+(q-1+(Table.Walk.cons (L:=(G)) c w).deg)+r+1=j := by
    simp only [V,j,deg_nil,deg_cons,zero_add]
  have hFollowing : following f (n:=j) V b (.cons c w) hIn =
      twist (V.deg+r+(q-1)) z :=
    (following_cons (n:=j) f V b c w hIn).trans rfl
  have e : p+(W.deg+r)=n := (congrArg (fun k₀ : ℤ => p+k₀) I.2.1).trans I.2.2.1
  have hFront : Table.Walk.front f (n:=n) (.cons a W) I.2.2.2 = twist (r*(p-1)) (M z) :=
    (Table.Walk.front_cons (n:=n) f a W I.2.2.2).trans
      (congrArg (twist (r*(p-1)))
        (mright f W a (e:=rfl) (e':=I.2.1) (w:=e) (w':=I.2.2.1)))
  constructor
  · exact congrArg (twist ((r+1)*(p-1)))
      ((congrArg M hFollowing).trans (twist_map M (V.deg+r+(q-1)) z))
  · exact congrArg (twist (A.deg+(r+1)+(q-1))) hFront

#print axioms originalResidueGraphDisjointFrontFollowing_values31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
