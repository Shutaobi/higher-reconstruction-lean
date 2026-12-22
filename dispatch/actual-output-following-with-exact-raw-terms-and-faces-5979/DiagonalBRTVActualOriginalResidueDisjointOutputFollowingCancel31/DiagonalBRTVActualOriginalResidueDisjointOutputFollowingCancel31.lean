import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkRawDiff31

/-! One disjoint output-differential/following pair on the same
literal κ,mixed,right word. The output map is precisely the
transported d factor of rawDiffAt31, at the common shortened
word degree. The two minus signs come from subtracting the
actual following contribution, in the two orders. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Y Z : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphDisjointOutputFollowing_cancel31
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
    let W : Table.Walk (G) (.inr Z) (.inl ()) := A.append (.cons bc w)
    let m : ℤ := W.deg+r
    let C := (G).hom (.inr Z) (.inl ())
    let T : C.X m →ₗ[k] C.X n :=
      (rawDiffTransportLM31 C (show m+1=n by
        have h₀ : p-1+(q-1+(t-1+w.deg))+r+2=n := by simpa only [deg_cons] using h
        simp only [m,W,A,V,deg_append,deg_cons,deg_nil,zero_add,add_zero]
        omega)).comp (C.d m)
    T (-(following f (n:=m) A b (.cons c w)
        (by simp only [m,W,deg_append,deg_cons]; omega))) +
      (-twist (A.deg+(r+1)+(q-1)) (T (f W rfl))) = 0 := by
  intro V A bc W m C T
  have hc : A.deg+(q-1+(Table.Walk.cons (L:=(G)) c w).deg)+r+1=m := by
    simp only [m,W,deg_append,deg_cons]
    omega
  have hRead : following f (n:=m) A b (.cons c w) hc =
      twist (A.deg+r+(q-1)) (f W rfl) :=
    (following_cons (n:=m) f A b c w hc).trans rfl
  have hExp : A.deg+(r+1)+(q-1)=(A.deg+r+(q-1))+1 := by omega
  change T (-(following f (n:=m) A b (.cons c w) hc)) +
    (-twist (A.deg+(r+1)+(q-1)) (T (f W rfl))) = 0
  rw [hRead,map_neg T,twist_map T,hExp,twist_succ,neg_neg,neg_add_cancel]

#print axioms originalResidueGraphDisjointOutputFollowing_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
