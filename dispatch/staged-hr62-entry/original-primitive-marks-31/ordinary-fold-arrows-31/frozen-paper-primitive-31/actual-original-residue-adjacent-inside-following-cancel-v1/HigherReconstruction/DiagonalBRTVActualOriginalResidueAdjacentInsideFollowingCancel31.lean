import HigherReconstruction.DiagonalBRTVActualOriginalResidueAdjacentInsideFollowingIndices31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueKappaMixedSlotLeibniz31
import HigherReconstruction.DiagonalWalkRawLinearFaces31

/-! The three native paths of one adjacent inside/following
overlap on the original κ,mixed,right word. They use the
same contracted mixed slot and the same output degree. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Y Z : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphAdjacentInsideFollowing_cancel31
    (f : multilinearTerms31 (G) r) (v : Table.Walk (G) (.inl ()) (.inl ()))
    (a : ((G).hom (.inl ()) (.inl ())).X p)
    (b : ((G).hom (.inr Y) (.inl ())).X q)
    (c : ((G).hom (.inr X) (.inr Y)).X t)
    (w : Table.Walk (G) (.inr Z) (.inr X))
    (h : (v.append (Table.Walk.cons (L:=(G)) a (.cons b (.cons c w)))).deg+r+2=n) :
    let W := Table.Walk.cons (L:=(G)) c w
    let P := v.append (.cons a (Table.Walk.nil (L:=(G)) (Sum.inl ())))
    let I := originalResidueGraphAdjacentInsideFollowing_indices31 S (r:=r) (n:=n) v a b c w h
    let F : TermsAt (G) r := rawCoeff31 f.val
    let ab : ((G).hom (.inr Y) (.inl ())).X (p+q) :=
      (G).m (a:=.inr Y) (b:=.inl ()) (c:=.inl ()) rfl a b
    let da := ((G).hom (.inl ()) (.inl ())).d p a
    let db := ((G).hom (.inr Y) (.inl ())).d q b
    twist (v.deg+(r+1)+(p-1)) (Table.Walk.inside F (n:=n) v ab W I.2.2.1) +
      (-twist (v.deg+(r+1)) (following F (n:=n) v da (.cons b W) I.2.2.2.1)) +
      (-twist (P.deg+(r+1)) (following F (n:=n) v a (.cons db W) I.2.2.2.2.1)) = 0 := by
  intro W P I F ab da db
  let j : ℤ := (p+q)+1
  have hj : v.deg+(j-1+W.deg)+r=n := I.2.2.2.2.2
  have eA : (p+1)+q=j := by dsimp only [j]; omega
  have eB : p+(q+1)=j := by dsimp only [j]; omega
  let zd : ((G).hom (.inr Y) (.inl ())).X j := ((G).hom (.inr Y) (.inl ())).d (p+q) ab
  let za : ((G).hom (.inr Y) (.inl ())).X j :=
    (G).m (a:=.inr Y) (b:=.inl ()) (c:=.inl ()) eA da b
  let zb : ((G).hom (.inr Y) (.inl ())).X j :=
    (G).m (a:=.inr Y) (b:=.inl ()) (c:=.inl ()) eB a db
  let x₀ : ((G).hom (.inr Z) (.inl ())).X n := Slot F v W hj zd
  let x₁ : ((G).hom (.inr Z) (.inl ())).X n := Slot F v W hj za
  let x₂ : ((G).hom (.inr Z) (.inl ())).X n := Slot F v W hj zb
  have hValue : x₀=x₁+twist p x₂ :=
    originalResidueGraphKappaMixedSlotLeibniz31 S f v a b c w hj
  let o₀ : ℤ := v.deg+(r+1)+(p-1)
  let o₁ : ℤ := v.deg+(r+1)
  let o₂ : ℤ := P.deg+(r+1)
  let i₀ : ℤ := v.deg+r
  let i₁ : ℤ := v.deg+r+((p+1)-1)
  let i₂ : ℤ := v.deg+r+(p-1)
  let s₀ : ℤ := o₀+i₀
  let s₂ : ℤ := o₂+i₂
  have h₁Sign : o₁+i₁=s₀+1 := I.1
  have h₂Sign : s₂+1=s₀+p := I.2.1
  have hA : v.deg+(((p+1)+q)-1+W.deg)+r=n := by
    have ha := I.2.2.2.1
    omega
  have hB : v.deg+((p+(q+1))-1+W.deg)+r=n := by
    have hb := I.2.2.2.2.1
    omega
  have moveA (k₀ : ℤ) (e : (p+1)+q=k₀) (hk : v.deg+(k₀-1+W.deg)+r=n) :
      Slot F v W hA ((G).m (a:=.inr Y) (b:=.inl ()) (c:=.inl ()) rfl da b) =
        Slot F v W hk ((G).m (a:=.inr Y) (b:=.inl ()) (c:=.inl ()) e da b) := by
    subst k₀
    rfl
  have moveB (k₀ : ℤ) (e : p+(q+1)=k₀) (hk : v.deg+(k₀-1+W.deg)+r=n) :
      Slot F v W hB ((G).m (a:=.inr Y) (b:=.inl ()) (c:=.inl ()) rfl a db) =
        Slot F v W hk ((G).m (a:=.inr Y) (b:=.inl ()) (c:=.inl ()) e a db) := by
    subst k₀
    rfl
  have hRead₀ : Table.Walk.inside F (n:=n) v ab W I.2.2.1 = -twist i₀ x₀ := rfl
  have hRead₁ : following F (n:=n) v da (.cons b W) I.2.2.2.1 = twist i₁ x₁ :=
    (following_cons (n:=n) F v da b W I.2.2.2.1).trans
      (congrArg (twist i₁) (moveA j eA hj))
  have hRead₂ : following F (n:=n) v a (.cons db W) I.2.2.2.2.1 = twist i₂ x₂ :=
    (following_cons (n:=n) F v a db W I.2.2.2.2.1).trans
      (congrArg (twist i₂) (moveB j eB hj))
  have combine (s t₀ : ℤ) (x : ((G).hom (.inr Z) (.inl ())).X n) :
      twist s (twist t₀ x) = twist (s+t₀) x := by
    unfold twist
    split <;> split <;> split <;> first | omega | rw [neg_neg] | rfl
  have twistNeg (s : ℤ) (x : ((G).hom (.inr Z) (.inl ())).X n) :
      twist s (-x) = -twist s x := by
    simpa only [rawTwistLM31_apply] using
      map_neg (rawTwistLM31 (k:=k) (((G).hom (.inr Z) (.inl ())).X n) s) x
  have twistAdd (s : ℤ) (x y : ((G).hom (.inr Z) (.inl ())).X n) :
      twist s (x+y) = twist s x + twist s y := by
    simpa only [rawTwistLM31_apply] using
      map_add (rawTwistLM31 (k:=k) (((G).hom (.inr Z) (.inl ())).X n) s) x y
  let U := twist s₀ x₁
  let V := -twist s₂ x₂
  have hSum : twist s₀ x₀ = U+V := by
    calc
      _ = twist s₀ (x₁+twist p x₂) := congrArg (twist s₀) hValue
      _ = twist s₀ x₁ + twist s₀ (twist p x₂) := twistAdd s₀ x₁ (twist p x₂)
      _ = twist s₀ x₁ + twist (s₂+1) x₂ :=
        congrArg (fun y => twist s₀ x₁+y)
          ((combine s₀ p x₂).trans (congrArg (fun i : ℤ => twist i x₂) h₂Sign.symm))
      _ = U+V := congrArg (fun y => twist s₀ x₁+y) (twist_succ s₂ x₂)
  have hTerm₀ : twist o₀ (Table.Walk.inside F (n:=n) v ab W I.2.2.1) = -(U+V) := by
    rw [hRead₀,twistNeg,combine]
    exact congrArg Neg.neg hSum
  have hTerm₁ : -twist o₁ (following F (n:=n) v da (.cons b W) I.2.2.2.1) = U := by
    rw [hRead₁,combine,h₁Sign,twist_succ,neg_neg]
  have hTerm₂ : -twist o₂ (following F (n:=n) v a (.cons db W) I.2.2.2.2.1) = V := by
    rw [hRead₂,combine]
  change twist o₀ (Table.Walk.inside F (n:=n) v ab W I.2.2.1) +
    (-twist o₁ (following F (n:=n) v da (.cons b W) I.2.2.2.1)) +
    (-twist o₂ (following F (n:=n) v a (.cons db W) I.2.2.2.2.1)) = 0
  rw [hTerm₀,hTerm₁,hTerm₂,add_assoc,neg_add_cancel]

#print axioms originalResidueGraphAdjacentInsideFollowing_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
