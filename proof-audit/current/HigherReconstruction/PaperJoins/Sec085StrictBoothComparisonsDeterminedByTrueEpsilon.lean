import HigherReconstruction.PaperJoins.Sec085LiteralBoothWordComparisonAtColumn

/-! In the literal dg quotient two marked comparisons which agree on
the normalized degree minus one generator agree on every cochain,
before localization or CW comparison. The ordinary coefficient arrows
already agree by definition. The only steps are the graded multiplication
law, induction on the alternating words, and their actual finite span. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive.COS HHBarMap.DGSide
open FiniteQuotient FiniteQuotient.Standard
open Characteristic.K.HExt.Polar BRTV BRTV.BoundedQuotient
set_option autoImplicit false
set_option maxRecDepth 9200
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
local notation "Λ₀" => Module.End R (R × M)
local notation "Xq" => actualSYBoothSourceData85 k R M
local notation "Dq" => full (actualSYBoothSourceData85 k R M)
variable (B C : NativeLiteralWordBoothComparison85 k R M)

private def nativeLiteralSameWordOnGrade85 (n : ℤ) (x : (Dq).T) : Prop :=
  ∀ hx : x ∈ (Dq).W n, B.map n ⟨x,hx⟩ = C.map n ⟨x,hx⟩

private theorem nativeLiteralSameWordCoeff85 (a : Λ₀) :
    nativeLiteralSameWordOnGrade85 B C 0 ((Xq).i a) :=
  fun _ => (B.coefficient a).trans (C.coefficient a).symm

private theorem nativeLiteralSameWordMul85 {p q r : ℤ} (e : p+q=r)
    {x y : (Dq).T} (hx : x ∈ (Dq).W p) (hy : y ∈ (Dq).W q)
    (fx : nativeLiteralSameWordOnGrade85 B C p x) (fy : nativeLiteralSameWordOnGrade85 B C q y) :
    nativeLiteralSameWordOnGrade85 B C r (x*y) := by
  subst r
  intro hab
  change B.map (p+q) (nativeGradeProduct85 (Dq) (⟨x,hx⟩ : (Dq).W p) (⟨y,hy⟩ : (Dq).W q)) =
    C.map (p+q) (nativeGradeProduct85 (Dq) (⟨x,hx⟩ : (Dq).W p) (⟨y,hy⟩ : (Dq).W q))
  rw [B.mul,C.mul,fx hx,fy hy]

omit [Module.Finite R M] in
private theorem nativeLiteralSourceWordGrade85 {n : ℕ} (w : HAdjoin.Word Λ₀ n) :
    (Xq).word w ∈ (Dq).W (-(n:ℤ)) := by
  change (Xq).word w ∈ (Xq).signedPiece (-(n:ℤ))
  rw [(Xq).signed_nonpos (by omega : -(n:ℤ) ≤ 0)]
  simpa using (Xq).word_mem w

omit [Module.Finite R M] in
private theorem nativeLiteralSourceMarkGrade85 :
    (Xq).hc ∈ (Dq).W (-1) := by
  change (Xq).hc ∈ (Xq).signedPiece (-1)
  rw [(Xq).signed_nonpos (by decide : (-1:ℤ) ≤ 0)]
  exact (Xq).h_mem

theorem actualStrictBoothComparisonsDeterminedByGenerator85
    (mark : B.map (-1) ⟨(Xq).hc,nativeLiteralSourceMarkGrade85 (k:=k) (R:=R) (M:=M)⟩ =
      C.map (-1) ⟨(Xq).hc,nativeLiteralSourceMarkGrade85 (k:=k) (R:=R) (M:=M)⟩) :
    ∀ (i : ℤ) (x : (Dq).W i), B.map i x = C.map i x := by
  have hm : nativeLiteralSameWordOnGrade85 B C (-1) (Xq).hc := fun _ => mark
  have hword : ∀ {n : ℕ} (w : HAdjoin.Word Λ₀ n),
      nativeLiteralSameWordOnGrade85 B C (-(n:ℤ)) ((Xq).word w) := by
    intro n w
    induction w with
    | atom a => exact nativeLiteralSameWordCoeff85 B C a
    | @more n a w ih =>
      have ha : (Xq).i a ∈ (Dq).W 0 := (Xq).i_mem a
      have hh := nativeLiteralSourceMarkGrade85 (k:=k) (R:=R) (M:=M)
      have hp : (Xq).i a * (Xq).hc ∈ (Dq).W (-1) := (Dq).valid.product ha hh
      have h₁ : nativeLiteralSameWordOnGrade85 B C (-1) ((Xq).i a * (Xq).hc) :=
        nativeLiteralSameWordMul85 B C (zero_add (-1:ℤ)) ha hh (nativeLiteralSameWordCoeff85 B C a) hm
      exact nativeLiteralSameWordMul85 B C (show (-1:ℤ)+ -(n:ℤ) = -(↑(n+1):ℤ) by omega)
        hp (nativeLiteralSourceWordGrade85 (k:=k) (R:=R) (M:=M) w) h₁ ih
  intro i x
  by_cases hi : (0:ℤ) < i
  · have hx := x.property
    change x.val ∈ (Xq).signedPiece i at hx
    rw [(Xq).signed_pos hi,Submodule.mem_bot] at hx
    have h0 : x=0 := Subtype.ext hx
    rw [h0,map_zero,map_zero]
  · let n := i.natAbs
    have hn : -(n:ℤ)=i := by dsimp [n]; omega
    let ker := LinearMap.ker (B.map i - C.map i)
    let carrier : Submodule k (Dq).T := ker.map ((Dq).W i).subtype
    have cover : (Xq).piece n ≤ carrier := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,rfl⟩
      have hw : (Xq).word w ∈ (Dq).W i := hn ▸ nativeLiteralSourceWordGrade85 (k:=k) (R:=R) (M:=M) w
      have ew : nativeLiteralSameWordOnGrade85 B C i ((Xq).word w) := hn ▸ hword w
      refine ⟨⟨(Xq).word w,hw⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
      exact sub_eq_zero.mpr (ew hw)
    have hx := x.property
    change x.val ∈ (Xq).signedPiece i at hx
    rw [(Xq).signed_nonpos (le_of_not_gt hi)] at hx
    obtain ⟨z,hz,ez⟩ := cover hx
    have e : z = x := Subtype.ext ez
    subst z
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hz)

#print axioms actualStrictBoothComparisonsDeterminedByGenerator85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end