import HigherReconstruction.PaperJoins.Sec085NativeBoothHChoiceSupportedTriangularDerivation

/-! The supported contraction choice is immaterial to all cohomology
degrees. The proof uses the exact twisted derivation on the relation
quotient and checks its degree and differential on every alternating
word, then extends by the actual homogeneous span theorem. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive.COS HHBarMap.DGSide HAdjoin HHArityCone
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
variable (X : HAdjoin.Data k Λ) (Y : AlgebraDG k)
variable (F G : StrictDG (full X).W (full X).d Y.W Y.d)
variable (same : ∀ a : Λ, F.alg (X.i a) = G.alg (X.i a))
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

local notation "H₀" => nativeBoothHOperator85 X Y F G same
local notation "b" => nativeBoothHPrimitive85 X Y F G
local notation "f" => F.alg
local notation "g" => G.alg

private theorem nativeBoothHWord_sourceGrade85 {n : ℕ} (w : HAdjoin.Word Λ n) :
    X.word w ∈ (full X).W (-(n:ℤ)) := by
  change X.word w ∈ X.signedPiece (-(n:ℤ))
  rw [X.signed_nonpos (by omega : -(n:ℤ)≤0)]
  simpa using X.word_mem w

private theorem nativeBoothH_i_sourceGrade85 (a : Λ) : X.i a ∈ (full X).W 0 :=
  X.i_mem a

private def nativeBoothHPrefix85 (a : Λ) : X.Q := X.i a * X.hc

local notation "P" => nativeBoothHPrefix85 X

private theorem nativeBoothHPrefixGrade85 (a : Λ) : P a ∈ (full X).W (-1) := by
  have hh : X.hc ∈ (full X).W (-1) := by
    change X.hc ∈ X.signedPiece (-1)
    rw [X.signed_nonpos (by decide : (-1:ℤ)≤0)]
    exact X.h_mem
  exact (full X).valid.product (nativeBoothH_i_sourceGrade85 X a) hh

private theorem nativeBoothHPrefixSign85 (a : Λ) : X.sign (P a) = -(P a) := by
  unfold nativeBoothHPrefix85
  rw [map_mul,X.sign_i,X.sign_h,X.mul_neg]

private theorem nativeBoothHPrefixD85 (a : Λ) : X.d (P a) = X.i (a*X.e) := by
  unfold nativeBoothHPrefix85
  rw [X.leibniz,X.d_i,X.d_h,X.sign_i,zero_mul,zero_add,map_mul]

theorem nativeBoothHPrefixValue85 (a : Λ) : H₀ (P a) = f (X.i a)*b := by
  unfold nativeBoothHPrefix85
  rw [nativeBoothH_leibniz85 X Y F G same, X.sign_i,
    nativeBoothH_i85 X Y F G same, nativeBoothH_h85 X Y F G same,zero_mul,add_zero]

theorem nativeBoothHPrefixHGrade85 (a : Λ) : H₀ (P a) ∈ Y.W (-2) := by
  rw [nativeBoothHPrefixValue85 X Y F G same]
  exact Y.valid.product (F.grade (nativeBoothH_i_sourceGrade85 X a))
    (nativeBoothHPrimitive_grade85 X Y F G)

theorem nativeBoothHPrefixHD85 (a : Λ) : Y.d (H₀ (P a)) = f (P a)-g (P a) := by
  have hc : Y.d (f (X.i a))=0 := by
    rw [← F.chain]; change f (X.d (X.i a))=0; rw [X.d_i,map_zero]
  rw [nativeBoothHPrefixValue85 X Y F G same, Y.valid.leibniz (F.grade (nativeBoothH_i_sourceGrade85 X a)),
    hc,zero_mul,zero_add,PeifferBar.Windows.sign_nat,show (0:ℤ).natAbs=0 by decide,pow_zero,one_smul,
    nativeBoothHPrimitive_d85 X Y F G same,mul_sub]
  unfold nativeBoothHPrefix85
  rw [map_mul f,map_mul g,same a]

theorem nativeBoothHMore85 (a : Λ) (w : X.Q) :
    H₀ (P a*w) = H₀ (P a)*g w - f (P a)*H₀ w := by
  rw [nativeBoothH_leibniz85 X Y F G same,nativeBoothHPrefixSign85 X,map_neg,neg_mul,sub_eq_add_neg,add_comm]

private theorem nativeBoothHDPrefixValue85 (a : Λ) : H₀ (X.d (P a)) = 0 := by
  rw [nativeBoothHPrefixD85 X,nativeBoothH_i85 X Y F G same]
private theorem nativeBoothHDPrefixSign85 (a : Λ) : X.sign (X.d (P a)) = X.d (P a) := by
  rw [nativeBoothHPrefixD85 X,X.sign_i]

private theorem nativeBoothHWordGrade85 {n : ℕ} (w : HAdjoin.Word Λ n) :
    H₀ (X.word w) ∈ Y.W (-(n:ℤ)-1) := by
  induction w with
  | atom a =>
    change H₀ (X.i a) ∈ Y.W (-(0:ℤ)-1)
    rw [nativeBoothH_i85 X Y F G same]
    exact (Y.W _).zero_mem
  | @more n a w ih =>
    change H₀ (P a*X.word w) ∈ Y.W (-(↑(n+1):ℤ)-1)
    rw [nativeBoothHMore85 X Y F G same]
    have ha := Y.valid.product (nativeBoothHPrefixHGrade85 X Y F G same a)
      (G.grade (nativeBoothHWord_sourceGrade85 X w))
    have hb := Y.valid.product (F.grade (nativeBoothHPrefixGrade85 X a)) ih
    rw [show (-2:ℤ)+ -(n:ℤ)=-(↑(n+1):ℤ)-1 by omega] at ha
    rw [show (-1:ℤ)+ (-(n:ℤ)-1)=-(↑(n+1):ℤ)-1 by omega] at hb
    exact (Y.W _).sub_mem ha hb

private theorem nativeBoothHPieceGrade85 {n : ℕ} {q : X.Q} (hq : q ∈ X.piece n) :
    H₀ q ∈ Y.W (-(n:ℤ)-1) := by
  have h := (Submodule.span_le.mpr (show Set.range (fun w : HAdjoin.Word Λ n => X.word w) ⊆
      ↑((Y.W (-(n:ℤ)-1)).comap H₀) by
    rintro _ ⟨w,rfl⟩; exact nativeBoothHWordGrade85 X Y F G same w))
  exact h hq

/-- The chain homotopy lowers degree by one, including all negative
weights of Q and its empty positive weights. -/
theorem nativeBoothHOperator_grade85 {i : ℤ} {q : X.Q} (hq : q ∈ (full X).W i) :
    H₀ q ∈ Y.W (i-1) := by
  change q ∈ X.signedPiece i at hq
  by_cases hi : (0:ℤ) < i
  · rw [X.signed_pos hi,Submodule.mem_bot] at hq
    rw [hq,map_zero]; exact (Y.W _).zero_mem
  · have hn : i≤0 := le_of_not_gt hi
    rw [X.signed_nonpos hn] at hq
    have h := nativeBoothHPieceGrade85 X Y F G same hq
    rw [show -(↑i.natAbs:ℤ)=i by omega] at h
    exact h

/-- Differential sign at a prefix: its image f(p) has degree −1,
whereas H(p) has degree −2, so their Leibniz signs are respectively − and +. -/
private theorem nativeBoothHWordChain85 {n : ℕ} (w : HAdjoin.Word Λ n) :
    Y.d (H₀ (X.word w)) + H₀ (X.d (X.word w)) = f (X.word w)-g (X.word w) := by
  induction w with
  | atom a =>
    change Y.d (H₀ (X.i a))+H₀ (X.d (X.i a))=f (X.i a)-g (X.i a)
    rw [nativeBoothH_i85 X Y F G same,X.d_i,map_zero,map_zero,zero_add,same a,sub_self]
  | @more n a w ih =>
    let p := P a
    let q := X.word w
    have hd₁ : Y.d (f p) = f (X.d p) := (F.chain p).symm
    have hd₂ : Y.d (g q) = g (X.d q) := (G.chain q).symm
    have hm : X.d (p*q) = X.d p*q-p*X.d q := by
      rw [X.leibniz,nativeBoothHPrefixSign85 X,X.neg_mul]
      exact (X.q_sub _ _).symm
    have hdp : H₀ (X.d p*q) = f (X.d p)*H₀ q := by
      rw [nativeBoothH_leibniz85 X Y F G same,
        nativeBoothHDPrefixSign85 X,nativeBoothHDPrefixValue85 X Y F G same,zero_mul,add_zero]
    have heven : Y.d (H₀ p*g q) =
        Y.d (H₀ p)*g q+(H₀ p)*Y.d (g q) := by
      rw [Y.valid.leibniz (nativeBoothHPrefixHGrade85 X Y F G same a),
        PeifferBar.Windows.sign_nat,show (-2:ℤ).natAbs=2 by decide,pow_two,neg_mul_neg,mul_one,one_smul]
    have hodd : Y.d (f p*H₀ q) =
        Y.d (f p)*H₀ q-f p*Y.d (H₀ q) := by
      rw [Y.valid.leibniz (F.grade (nativeBoothHPrefixGrade85 X a)),
        PeifferBar.Windows.sign_nat,show (-1:ℤ).natAbs=1 by decide,pow_one,neg_one_smul,sub_eq_add_neg]
    change Y.d (H₀ (p*q))+H₀ (X.d (p*q))=f (p*q)-g (p*q)
    have hhq : Y.d (H₀ q)+H₀ (X.d q)=f q-g q := ih
    calc
      _ = ((f p-g p)*g q+H₀ p*g (X.d q) -
          (f (X.d p)*H₀ q-f p*Y.d (H₀ q)))+
          (f (X.d p)*H₀ q-(H₀ p*g (X.d q)-f p*H₀ (X.d q))) := by
        rw [nativeBoothHMore85 X Y F G same a q,map_sub,heven,hodd,
          nativeBoothHPrefixHD85 X Y F G same a,hd₁,hd₂,hm,map_sub,hdp,
          nativeBoothHMore85 X Y F G same a (X.d q)]
      _ = (f p-g p)*g q+f p*(Y.d (H₀ q)+H₀ (X.d q)) := by rw [mul_add]; abel
      _ = f p*f q-g p*g q := by rw [hhq,sub_mul,mul_sub]; abel
      _ = f (p*q)-g (p*q) :=
        congrArg₂ (fun (x₁ x₂ : Y.T) => x₁-x₂) (F.alg.map_mul p q).symm (G.alg.map_mul p q).symm

/-- Exact chain homotopy equation on all of Q, not only word cycles. -/
theorem nativeBoothHOperator_chain85 (q : X.Q) :
    Y.d (H₀ q)+H₀ (X.d q)=f q-g q := by
  let fₗ : X.Q →ₗ[k] Y.T :=
    { toFun := fun x => F.alg x
      map_add' := fun x y => F.alg.map_add x y
      map_smul' := fun r x => F.alg.toLinearMap.map_smul r x }
  let gₗ : X.Q →ₗ[k] Y.T :=
    { toFun := fun x => G.alg x
      map_add' := fun x y => G.alg.map_add x y
      map_smul' := fun r x => G.alg.toLinearMap.map_smul r x }
  let L : X.Q →ₗ[k] Y.T := (Y.d.comp H₀ + (H₀).comp X.d) - (fₗ - gₗ)
  have hpiece : ∀ n, X.piece n ≤ LinearMap.ker L := by
    intro n
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    apply LinearMap.mem_ker.mpr
    change Y.d (H₀ (X.word w))+H₀ (X.d (X.word w))-
      (f (X.word w)-g (X.word w)) = 0
    exact sub_eq_zero.mpr (nativeBoothHWordChain85 X Y F G same w)
  have h := iSup_le hpiece
  rw [X.piece_span] at h
  have hq : q ∈ LinearMap.ker L := h Submodule.mem_top
  have hq' := LinearMap.mem_ker.mp hq
  change Y.d (H₀ q)+H₀ (X.d q)-(f q-g q)=0 at hq'
  exact sub_eq_zero.mp hq'

/- In every integer degree, all strict Q-actions that agree on the
literal ordinary algebra induce the same cohomology map. In particular
a nonpositive Booth comparison for any normalized contracting h
applies to the strictly constructed actual psi. -/
include same in
theorem nativeBoothHChoice_sameCohomology85 (i : ℤ) (a : HHPrimitive.COS.H (full X) i) :
    F.onH i a=G.onH i a := by
  obtain ⟨z,rfl⟩ := (At.boundaries (full X).W (full X).d i).mkQ_surjective a
  rw [StrictDG.onH_mk,StrictDG.onH_mk]
  apply (Submodule.Quotient.eq _).mpr
  have hz : X.d z.val=0 := z.property.2
  have hd := nativeBoothHOperator_chain85 X Y F G same z.val
  rw [hz,map_zero,add_zero] at hd
  exact ⟨H₀ z.val,nativeBoothHOperator_grade85 X Y F G same z.property.1,hd⟩

#print axioms nativeBoothHOperator_grade85
#print axioms nativeBoothHOperator_chain85
#print axioms nativeBoothHChoice_sameCohomology85
end HigherReconstruction.PeifferBar.Adjoined
end
