import HigherReconstruction.DiagonalBRTVActualOriginalResidueMixedRightInsideLeibniz31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueMixedRightFollowingAlternatives31
import HigherReconstruction.DiagonalWalkRawLinearFaces31

/-! Only the three actual paths at the mixed/right pair of the
original κ,mixed,right word. The common slot has degree (q+t)+1,
and the compensated Leibniz sign uses the mixed degree q. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Y Z : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphMixedRightInsideFollowing_cancel31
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
    let bc : ((G).hom (.inr X) (.inl ())).X (q+t) :=
      (G).m (a:=.inr X) (b:=.inr Y) (c:=.inl ()) rfl b c
    let db := ((G).hom (.inr Y) (.inl ())).d q b
    let dc := ((G).hom (.inr X) (.inr Y)).d t c
    let I : A.deg+((q+t)-1+w.deg)+r+1=n ∧
      A.deg+((q+1)-1+(t-1+w.deg))+r+1=n ∧
      A.deg+(q-1+((t+1)-1+w.deg))+r+1=n ∧
      A.deg+(((q+t)+1)-1+w.deg)+r=n := by
        have h₀ : p-1+(q-1+(t-1+w.deg))+r+2=n := by simpa only [deg_cons] using h
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [A,V,deg_append,deg_cons,deg_nil,zero_add,add_zero] <;> omega
    twist (A.deg+(r+1)+(q-1)) (Table.Walk.inside F (n:=n) A bc w I.1) +
      (-twist (A.deg+(r+1)) (following F (n:=n) A db (.cons c w) I.2.1)) +
      (-twist (P.deg+(r+1)) (following F (n:=n) A b (.cons dc w) I.2.2.1)) = 0 := by
  intro V A P F bc db dc I
  let x : ((G).hom (.inr X) (.inl ())).X ((q+t)+1) :=
    (G).m (a:=.inr X) (b:=.inr Y) (c:=.inl ())
      (show (q+1)+t=(q+t)+1 by omega) db c
  let y : ((G).hom (.inr X) (.inl ())).X ((q+t)+1) :=
    (G).m (a:=.inr X) (b:=.inr Y) (c:=.inl ())
      (show q+(t+1)=(q+t)+1 by omega) b dc
  let z₁ : ((G).hom (.inr Z) (.inl ())).X n := Slot F A w I.2.2.2 x
  let z₂ : ((G).hom (.inr Z) (.inl ())).X n := Slot F A w I.2.2.2 y
  let o₀ : ℤ := A.deg+(r+1)+(q-1)
  let o₁ : ℤ := A.deg+(r+1)
  let o₂ : ℤ := P.deg+(r+1)
  let i₀ : ℤ := A.deg+r
  let i₁ : ℤ := A.deg+r+((q+1)-1)
  let i₂ : ℤ := A.deg+r+(q-1)
  let s₀ : ℤ := o₀+i₀
  let s₂ : ℤ := o₂+i₂
  have hSign₁ : o₁+i₁=s₀+1 := by
    dsimp only [o₁,i₁,s₀,o₀,i₀]
    omega
  have hSign₂ : s₂+1=s₀+q := by
    dsimp only [s₂,o₂,i₂,s₀,o₀,i₀,P]
    rw [deg_append,deg_cons,deg_nil]
    omega
  have hRead₀ : Table.Walk.inside F (n:=n) A bc w I.1 =
      -twist i₀ (z₁+twist q z₂) :=
    originalResidueGraphMixedRightInsideLeibniz31 S f a b c w h
  have hBoth := originalResidueGraphMixedRightFollowingAlternatives31 S f a b c w h
  have hRead₁ : -twist o₁ (following F (n:=n) A db (.cons c w) I.2.1) =
      -twist o₁ (twist i₁ z₁) := hBoth.1
  have hRead₂ : -twist o₂ (following F (n:=n) A b (.cons dc w) I.2.2.1) =
      -twist o₂ (twist i₂ z₂) := hBoth.2
  have combine (s u₀ : ℤ) (z : ((G).hom (.inr Z) (.inl ())).X n) :
      twist s (twist u₀ z) = twist (s+u₀) z := by
    unfold twist
    split <;> split <;> split <;> first | omega | rw [neg_neg] | rfl
  have twistNeg (s : ℤ) (z : ((G).hom (.inr Z) (.inl ())).X n) :
      twist s (-z) = -twist s z := by
    simpa only [rawTwistLM31_apply] using
      map_neg (rawTwistLM31 (k:=k) (((G).hom (.inr Z) (.inl ())).X n) s) z
  have twistAdd (s : ℤ) (z u₀ : ((G).hom (.inr Z) (.inl ())).X n) :
      twist s (z+u₀) = twist s z + twist s u₀ := by
    simpa only [rawTwistLM31_apply] using
      map_add (rawTwistLM31 (k:=k) (((G).hom (.inr Z) (.inl ())).X n) s) z u₀
  let L₁ := twist s₀ z₁
  let L₂ := -twist s₂ z₂
  have hSum : twist s₀ (z₁+twist q z₂) = L₁+L₂ := by
    calc
      _ = twist s₀ z₁ + twist s₀ (twist q z₂) := twistAdd s₀ z₁ (twist q z₂)
      _ = twist s₀ z₁ + twist (s₂+1) z₂ :=
        congrArg (fun z => twist s₀ z₁+z)
          ((combine s₀ q z₂).trans (congrArg (fun i : ℤ => twist i z₂) hSign₂.symm))
      _ = L₁+L₂ := congrArg (fun z => twist s₀ z₁+z) (twist_succ s₂ z₂)
  have hTerm₀ : twist o₀ (Table.Walk.inside F (n:=n) A bc w I.1) = -(L₁+L₂) := by
    rw [hRead₀,twistNeg,combine]
    exact congrArg Neg.neg hSum
  have hTerm₁ : -twist o₁ (following F (n:=n) A db (.cons c w) I.2.1) = L₁ := by
    rw [hRead₁,combine,hSign₁,twist_succ,neg_neg]
  have hTerm₂ : -twist o₂ (following F (n:=n) A b (.cons dc w) I.2.2.1) = L₂ := by
    rw [hRead₂,combine]
  change twist o₀ (Table.Walk.inside F (n:=n) A bc w I.1) +
    (-twist o₁ (following F (n:=n) A db (.cons c w) I.2.1)) +
    (-twist o₂ (following F (n:=n) A b (.cons dc w) I.2.2.1)) = 0
  rw [hTerm₀,hTerm₁,hTerm₂,add_assoc,neg_add_cancel]

#print axioms originalResidueGraphMixedRightInsideFollowing_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
