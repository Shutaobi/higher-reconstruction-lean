import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkRecursion

/-! The leading overlap at the actual first κ and mixed letters.
Taking two leading actions and taking the first binary face
then the leading action have the same coefficient. Their
original signs differ by an odd shift. No other scan position
or terminal action is involved. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Y Z : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S

theorem originalResidueGraphKappaMixedLeadingFrontFork_cancel31
    (f : TermsAt (G) r)
    (a : ((G).hom (.inl ()) (.inl ())).X p)
    (b : ((G).hom (.inr Y) (.inl ())).X q)
    (c : ((G).hom (.inr X) (.inr Y)).X t)
    (w : Table.Walk (G) (.inr Z) (.inr X))
    (h : (Table.Walk.cons (L:=(G)) a (.cons b (.cons c w))).deg+r+2=n) :
    let V : Table.Walk (G) (.inl ()) (.inl ()) :=
      Table.Walk.nil (L:=(G)) (Sum.inl ())
    let W := Table.Walk.cons (L:=(G)) c w
    let ab : ((G).hom (.inr Y) (.inl ())).X (p+q) :=
      (G).m (a:=.inr Y) (b:=.inl ()) (c:=.inl ()) rfl a b
    let j : ℤ := q+(W.deg+r)
    let M : ((G).hom (.inr Z) (.inl ())).X j →ₗ[k] ((G).hom (.inr Z) (.inl ())).X n :=
      (G).m (a:=.inr Z) (b:=.inl ()) (c:=.inl ())
        (show p+j=n by
          have h₀ : p-1+(q-1+(t-1+w.deg))+r+2=n := by simpa only [deg_cons] using h
          simp only [j,W,deg_cons]
          omega) a
    twist ((r+1)*(p-1))
        (M (Table.Walk.front f (n:=j) (.cons b W) (by simp only [j,deg_cons]; omega))) +
      twist (V.deg+(r+1)+(p-1))
        (Table.Walk.front f (n:=n) (.cons ab W) (by
          have h₀ : p-1+(q-1+(t-1+w.deg))+r+2=n := by simpa only [deg_cons] using h
          simp only [W,deg_cons]
          omega)) = 0 := by
  intro V W ab j M
  have h₀ : p-1+(q-1+W.deg)+r+2=n := by simpa only [W,deg_cons] using h
  have hB : q-1+W.deg+r+1=j := by dsimp only [j]; omega
  have hAB : (p+q)-1+W.deg+r+1=n := by omega
  have hOut : (p+q)+(W.deg+r)=n := by omega
  let d₀ : ((G).hom (.inr Z) (.inr Y)).X (W.deg+r) := f W rfl
  let bd : ((G).hom (.inr Z) (.inl ())).X j :=
    (G).m (a:=.inr Z) (b:=.inr Y) (c:=.inl ()) rfl b d₀
  let abd : ((G).hom (.inr Z) (.inl ())).X n :=
    (G).m (a:=.inr Z) (b:=.inr Y) (c:=.inl ()) hOut ab d₀
  let z := M bd
  have hAssoc : abd=z :=
    (G).assoc (a:=.inr Z) (b:=.inr Y) (c:=.inl ()) (d:=.inl ()) rfl hOut a b d₀
  let e₁ := (r+1)*(p-1)
  let i₁ := r*(q-1)
  let e₂ := V.deg+(r+1)+(p-1)
  let i₂ := r*((p+q)-1)
  have hReadB : Table.Walk.front f (n:=j) (.cons b W) hB = twist i₁ bd :=
    Table.Walk.front_cons (n:=j) f b W hB
  have hReadAB : Table.Walk.front f (n:=n) (.cons ab W) hAB = twist i₂ abd :=
    Table.Walk.front_cons (n:=n) f ab W hAB
  have hFirst : M (Table.Walk.front f (n:=j) (.cons b W) hB) = twist i₁ z :=
    (congrArg M hReadB).trans (twist_map M i₁ bd)
  have hSecond : Table.Walk.front f (n:=n) (.cons ab W) hAB = twist i₂ z :=
    hReadAB.trans (congrArg (twist i₂) hAssoc)
  have hSign : e₂+i₂=(e₁+i₁)+2*r+1 := by
    dsimp only [e₂,i₂,e₁,i₁]
    simp only [V,deg_nil,zero_add]
    ring
  have hParity : (e₂+i₂)%2=((e₁+i₁)+1)%2 := by omega
  have combine (i j₀ : ℤ) (u₀ : ((G).hom (.inr Z) (.inl ())).X n) :
      twist i (twist j₀ u₀) = twist (i+j₀) u₀ := by
    unfold twist
    split <;> split <;> split <;> first | omega | rw [neg_neg] | rfl
  have hNeg : twist (e₂+i₂) z = -twist (e₁+i₁) z := by
    calc
      _ = twist ((e₁+i₁)+1) z := by unfold twist; rw [hParity]
      _ = _ := twist_succ (e₁+i₁) z
  calc
    _ = twist e₁ (twist i₁ z) + twist e₂ (twist i₂ z) :=
      congrArg₂ (fun U V₀ : ((G).hom (.inr Z) (.inl ())).X n => U+V₀)
        (congrArg (twist e₁) hFirst) (congrArg (twist e₂) hSecond)
    _ = twist (e₁+i₁) z + (-twist (e₁+i₁) z) :=
      congrArg₂ (fun U V₀ : ((G).hom (.inr Z) (.inl ())).X n => U+V₀)
        (combine e₁ i₁ z) ((combine e₂ i₂ z).trans hNeg)
    _ = 0 := add_neg_cancel _

#print axioms originalResidueGraphKappaMixedLeadingFrontFork_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
