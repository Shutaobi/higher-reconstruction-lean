import HigherReconstruction.PeifferGoodCut

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)

def signedPiece (n : ℤ) : Submodule k X.Q :=
  if 0 < n then ⊥ else X.piece n.natAbs

theorem signed_pos {n : ℤ} (hn : 0 < n) : X.signedPiece n = ⊥ := by
  rw [signedPiece,if_pos hn]

theorem signed_nonpos {n : ℤ} (hn : n ≤ 0) : X.signedPiece n = X.piece n.natAbs := by
  rw [signedPiece,if_neg (not_lt.mpr hn)]

def signedGrading : CompletedFiltration.Grading k X.Q where
  C := X.signedPiece
  d := X.d
  sq := X.d_sq
  shift := by
    intro n a ha
    rcases lt_trichotomy n 0 with hn|hn|hn
    · rw [X.signed_nonpos (by omega : n ≤ 0)] at ha
      rw [X.signed_nonpos (by omega : n+1 ≤ 0)]
      have hN : (n+1).natAbs = n.natAbs-1 := by omega
      rw [hN]
      exact X.d_piece a ha
    · subst n
      have h : a ∈ X.piece 0 := ha
      rw [X.d_piece0 a h]
      exact (X.signedPiece _).zero_mem
    · rw [X.signed_pos hn, Submodule.mem_bot] at ha
      rw [ha,map_zero]
      exact (X.signedPiece _).zero_mem

theorem signed_mul {m n : ℤ} {a b : X.Q} (ha : a ∈ X.signedPiece m) (hb : b ∈ X.signedPiece n) :
    a*b ∈ X.signedPiece (m+n) := by
  by_cases hm : m≤0
  · by_cases hn : n≤0
    · rw [X.signed_nonpos hm] at ha
      rw [X.signed_nonpos hn] at hb
      rw [X.signed_nonpos (by omega : m+n≤0)]
      have h : (m+n).natAbs = n.natAbs+m.natAbs := by omega
      rw [h]
      exact X.piece_mul ha hb
    · rw [X.signed_pos (by omega : 0<n), Submodule.mem_bot] at hb
      rw [hb,mul_zero]
      exact (X.signedPiece _).zero_mem
  · rw [X.signed_pos (by omega : 0<m), Submodule.mem_bot] at ha
    rw [ha,zero_mul]
    exact (X.signedPiece _).zero_mem

/-- The ordinary h-adjoined construction is an object of the
generic diagram of dg algebras. -/
def cutModel : GoodDGCut.Model k X.Q where
  gr := X.signedGrading
  one₀ := by
    change (1 : X.Q) ∈ X.piece 0
    rw [← X.i.map_one]
    exact X.i_mem 1
  mulC := X.signed_mul
  leibniz := by
    intro n a ha b
    change a ∈ X.signedPiece n at ha
    change X.d (a*b) = X.d a*b + (-1:k)^n.natAbs • (a*X.d b)
    by_cases hn : n≤0
    · rw [X.signed_nonpos hn] at ha
      exact X.graded_leibniz a b ha
    · rw [X.signed_pos (by omega : 0<n), Submodule.mem_bot] at ha
      simp [ha]

theorem cut_zero_piece : X.cutModel.cut.C 0 = X.piece 0 := by
  rw [CompletedFiltration.truncate_zero]
  change X.piece 0 ⊓ LinearMap.ker X.d = X.piece 0
  exact inf_eq_left.mpr (fun a ha => X.d_piece0 a ha)

theorem cut_odd_piece : X.cutModel.odd = X.piece 1 := by
  rw [GoodDGCut.Model.odd, CompletedFiltration.truncate_neg _ (by decide : (-1:ℤ)<0)]
  rfl

theorem cut_deep_piece : X.cutModel.deep = X.piece 2 := by
  rw [GoodDGCut.Model.deep, CompletedFiltration.truncate_neg _ (by decide : (-2:ℤ)<0)]
  rfl

end Data
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)


open TwoTerm

/-- Strict comparison in the existing actual homogeneous coordinates. -/
def toGood : X.actual.Map X.cutModel.fragment where
  even := X.even.val.codRestrict X.cutModel.even (fun a => X.cut_zero_piece.ge a.property)
  odd := (X.piece 1).subtype.codRestrict X.cutModel.odd
    (fun a => X.cut_odd_piece.ge a.property)
  deep := (X.piece 2).subtype.codRestrict X.cutModel.deep (fun a => X.cut_deep_piece.ge a.property)
  chain₁ _ := Subtype.ext rfl
  chain₂ _ := Subtype.ext rfl
  left _ _ := Subtype.ext rfl
  right _ _ := Subtype.ext rfl
  left₂ _ _ := Subtype.ext rfl
  right₂ _ _ := Subtype.ext rfl
  product _ _ := Subtype.ext rfl

def fromGood : X.cutModel.fragment.Map X.actual where
  even := X.cutModel.even.val.codRestrict X.even (fun a => X.cut_zero_piece.le a.property)
  odd := X.cutModel.odd.subtype.codRestrict (X.piece 1) (fun a => X.cut_odd_piece.le a.property)
  deep := X.cutModel.deep.subtype.codRestrict (X.piece 2) (fun a => X.cut_deep_piece.le a.property)
  chain₁ _ := Subtype.ext rfl
  chain₂ _ := Subtype.ext rfl
  left _ _ := Subtype.ext rfl
  right _ _ := Subtype.ext rfl
  left₂ _ _ := Subtype.ext rfl
  right₂ _ _ := Subtype.ext rfl
  product _ _ := Subtype.ext rfl

theorem good_inverse₁ : X.fromGood.comp X.toGood = X.actual.identity := by
  apply Fragment.Map.ext
  · exact AlgHom.ext (fun _ => Subtype.ext rfl)
  · exact LinearMap.ext (fun _ => Subtype.ext rfl)
  · exact LinearMap.ext (fun _ => Subtype.ext rfl)

theorem good_inverse₂ : X.toGood.comp X.fromGood = X.cutModel.fragment.identity := by
  apply Fragment.Map.ext
  · exact AlgHom.ext (fun _ => Subtype.ext rfl)
  · exact LinearMap.ext (fun _ => Subtype.ext rfl)
  · exact LinearMap.ext (fun _ => Subtype.ext rfl)

def fromWords : X.words.fragment.Map X.cutModel.fragment := X.toGood.comp X.toActual

def toWords : X.cutModel.fragment.Map X.words.fragment := X.fromActual.comp X.fromGood

theorem fromTo_even (a : X.cutModel.even) : X.fromWords.even (X.toWords.even a) = a :=
  Subtype.ext (congrArg (fun t : X.even => t.val) (X.evenIso.apply_symm_apply (X.fromGood.even a)))

theorem toFrom_even (a : Λ) : X.toWords.even (X.fromWords.even a) = a := X.evenIso.symm_apply_apply a

theorem fromTo_odd (a : X.cutModel.odd) : X.fromWords.odd (X.toWords.odd a) = a :=
  Subtype.ext (congrArg Subtype.val (X.degree1.apply_symm_apply (X.fromGood.odd a)))

theorem toFrom_odd (a : X.words.U) : X.toWords.odd (X.fromWords.odd a) = a :=
  X.degree1.symm_apply_apply a

theorem fromTo_deep (a : X.cutModel.deep) : X.fromWords.deep (X.toWords.deep a) = a :=
  Subtype.ext (congrArg Subtype.val (X.degree2.apply_symm_apply (X.fromGood.deep a)))

theorem toFrom_deep (a : X.words.V) : X.toWords.deep (X.fromWords.deep a) = a :=
  X.degree2.symm_apply_apply a

theorem words_inverse₁ : X.toWords.comp X.fromWords = X.words.fragment.identity :=
  Fragment.Map.ext (AlgHom.ext X.toFrom_even) (LinearMap.ext X.toFrom_odd)
    (LinearMap.ext X.toFrom_deep)

theorem words_inverse₂ : X.fromWords.comp X.toWords = X.cutModel.fragment.identity :=
  Fragment.Map.ext (AlgHom.ext X.fromTo_even) (LinearMap.ext X.fromTo_odd)
    (LinearMap.ext X.fromTo_deep)

end Data
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)


open TwoTerm

theorem cutD_inverse₁ :
    X.toWords.onD.comp X.fromWords.onD = LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨u,rfl⟩ := X.words.fragment.π_surjective q
  change X.toWords.onD (X.fromWords.onD (X.words.fragment.π u)) = X.words.fragment.π u
  rw [Fragment.Map.onD_π, Fragment.Map.onD_π]
  exact congrArg X.words.fragment.π (X.toFrom_odd u)

theorem cutD_inverse₂ :
    X.fromWords.onD.comp X.toWords.onD = LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨u,rfl⟩ := X.cutModel.fragment.π_surjective q
  change X.fromWords.onD (X.toWords.onD (X.cutModel.fragment.π u)) = X.cutModel.fragment.π u
  rw [Fragment.Map.onD_π, Fragment.Map.onD_π]
  exact congrArg X.cutModel.fragment.π (X.fromTo_odd u)

/-- The boundary quotient of the actual adjoined dga is the balanced
tensor module, with inverse descending the explicit vacuum evaluation. -/
def cutBalanced : X.words.D ≃ₗ[k] X.cutModel.fragment.D :=
  LinearEquiv.ofLinear X.fromWords.onD X.toWords.onD X.cutD_inverse₂ X.cutD_inverse₁

theorem cutBalanced_pure (x : X.words.L) (y : X.words.R) :
    X.cutBalanced (X.words.π (x ⊗ₜ[k] y)) =
      X.cutModel.fragment.π (X.fromWords.odd (x ⊗ₜ[k] y)) := rfl

theorem cutBalanced_inv (q : X.cutModel.odd) :
    X.cutBalanced.symm (X.cutModel.fragment.π q) = X.words.π (X.out1 q.val) :=
  congrArg X.words.π (X.degree1_inv (X.fromGood.odd q))

theorem cutBalanced_bd (u : X.words.D) :
    X.cutModel.fragment.bd (X.cutBalanced u) = X.fromWords.even (X.words.bd u) :=
  X.fromWords.strict.chain u

theorem cutBalanced_left (a : Λ) (u : X.words.D) :
    X.cutBalanced (X.words.fragment.quotientAction.L a u) =
      X.cutModel.fragment.quotientAction.L (X.fromWords.even a) (X.cutBalanced u) :=
  X.fromWords.strict.left a u

theorem cutBalanced_right (a : Λ) (u : X.words.D) :
    X.cutBalanced (X.words.fragment.quotientAction.R a u) =
      X.cutModel.fragment.quotientAction.R (X.fromWords.even a) (X.cutBalanced u) :=
  X.fromWords.strict.right a u

theorem cutH0_inverse₁ :
    X.toWords.onH0.comp X.fromWords.onH0 = AlgHom.id k X.words.fragment.H0 := by
  apply AlgHom.ext
  intro q
  obtain ⟨u,rfl⟩ := X.words.fragment.q_surjective q
  change X.toWords.onH0 (X.fromWords.onH0 (X.words.fragment.q u)) = X.words.fragment.q u
  rw [Fragment.Map.onH0_q, Fragment.Map.onH0_q]
  exact congrArg X.words.fragment.q (X.toFrom_even u)

theorem cutH0_inverse₂ :
    X.fromWords.onH0.comp X.toWords.onH0 = AlgHom.id k X.cutModel.fragment.H0 := by
  apply AlgHom.ext
  intro q
  obtain ⟨u,rfl⟩ := X.cutModel.fragment.q_surjective q
  change X.fromWords.onH0 (X.toWords.onH0 (X.cutModel.fragment.q u)) = X.cutModel.fragment.q u
  rw [Fragment.Map.onH0_q, Fragment.Map.onH0_q]
  exact congrArg X.cutModel.fragment.q (X.fromTo_even u)

/-- H⁰ comparison is an algebra isomorphism, not only a vector space identity. -/
def cutH0 : X.words.fragment.H0 ≃ₐ[k] X.cutModel.fragment.H0 :=
  AlgEquiv.ofAlgHom X.fromWords.onH0 X.toWords.onH0 X.cutH0_inverse₂ X.cutH0_inverse₁

theorem cutHminus_inverse₁ :
    X.toWords.onHminus.comp X.fromWords.onHminus = LinearMap.id := by
  apply LinearMap.ext
  intro h
  obtain ⟨u,rfl⟩ := X.words.fragment.class_surjective h
  change X.toWords.onHminus (X.fromWords.onHminus (X.words.fragment.classOf u)) =
    X.words.fragment.classOf u
  rw [Fragment.Map.onHminus_class, Fragment.Map.onHminus_class]
  exact congrArg X.words.fragment.classOf (Subtype.ext (X.toFrom_odd u.val))

theorem cutHminus_inverse₂ :
    X.fromWords.onHminus.comp X.toWords.onHminus = LinearMap.id := by
  apply LinearMap.ext
  intro h
  obtain ⟨u,rfl⟩ := X.cutModel.fragment.class_surjective h
  change X.fromWords.onHminus (X.toWords.onHminus (X.cutModel.fragment.classOf u)) = X.cutModel.fragment.classOf u
  rw [Fragment.Map.onHminus_class, Fragment.Map.onHminus_class]
  exact congrArg X.cutModel.fragment.classOf (Subtype.ext (X.fromTo_odd u.val))

/-- H⁻¹ comparison uses the actual kernels and images on both sides. -/
def cutHminus : X.words.fragment.Hminus ≃ₗ[k] X.cutModel.fragment.Hminus :=
  LinearEquiv.ofLinear X.fromWords.onHminus X.toWords.onHminus
    X.cutHminus_inverse₂ X.cutHminus_inverse₁


/-- Actual zero cohomology of the original h-algebra in balanced word
coordinates, with the multiplication identified by h0Coord_product. -/
def h0InWords : X.cutModel.rawH 0 ≃ₗ[k] X.words.fragment.H0 :=
  X.cutModel.h0Coord.trans X.cutH0.symm.toLinearEquiv

def hMinusInWords : X.cutModel.rawH (-1) ≃ₗ[k] X.words.fragment.Hminus :=
  X.cutModel.hMinusCoord.trans X.cutHminus.symm

end Data
end HigherReconstruction.HAdjoin
end

noncomputable section
namespace HigherReconstruction.HAdjoin

open scoped TensorProduct

namespace Data

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : Data k Λ)


open TwoTerm GoodDGCut PeifferBridge FixedPhi

variable {Γ : Type*} [Ring Γ] [Algebra k Γ] (Y : Data k Γ)
  (f : Arrow X.cutModel Y.cutModel)

/-- Endpoints are put in their actual balanced word coordinates; the dg
arrow between them need not come from a map of the original Λ's. -/
def wordArrow : X.words.fragment.Map Y.words.fragment :=
  Y.toWords.comp (f.fragment.comp X.fromWords)

theorem wordArrow_natural₀ (q : X.cutModel.rawH 0) :
    Y.h0InWords (f.onRaw 0 q) = (X.wordArrow Y f).onH0 (X.h0InWords q) := by
  change Y.toWords.onH0 (Y.cutModel.h0Coord (f.onRaw 0 q)) =
    (X.wordArrow Y f).onH0 (X.toWords.onH0 (X.cutModel.h0Coord q))
  rw [f.natural₀]
  obtain ⟨a,ha⟩ := X.cutModel.fragment.q_surjective (X.cutModel.h0Coord q)
  rw [← ha, Fragment.Map.onH0_q, Fragment.Map.onH0_q, Fragment.Map.onH0_q, Fragment.Map.onH0_q]
  change Y.words.fragment.q (Y.toWords.even (f.fragment.even a)) =
    Y.words.fragment.q (Y.toWords.even (f.fragment.even (X.fromWords.even (X.toWords.even a))))
  rw [X.fromTo_even]

set_option maxHeartbeats 800000 in
theorem wordArrow_naturalMinus (q : X.cutModel.rawH (-1)) :
    Y.hMinusInWords (f.onRaw (-1) q) = (X.wordArrow Y f).onHminus (X.hMinusInWords q) := by
  change Y.toWords.onHminus (Y.cutModel.hMinusCoord (f.onRaw (-1) q)) =
    (X.wordArrow Y f).onHminus (X.toWords.onHminus (X.cutModel.hMinusCoord q))
  rw [f.naturalMinus]
  obtain ⟨a,ha⟩ := X.cutModel.fragment.class_surjective (X.cutModel.hMinusCoord q)
  rw [← ha, f.fragment.onHminus_class, Y.toWords.onHminus_class,
    X.toWords.onHminus_class, (X.wordArrow Y f).onHminus_class]
  apply congrArg Y.words.fragment.classOf
  apply Subtype.ext
  apply congrArg Y.toWords.odd
  apply congrArg f.fragment.odd
  exact (X.fromTo_odd a.val).symm

theorem wordArrow_over {φ : X.words.fragment.H0 ≃ₐ[k] Y.words.fragment.H0}
    (hφ : ∀ q, Y.h0InWords (f.onRaw 0 q) = φ (X.h0InWords q)) :
    (X.wordArrow Y f).strict.Over φ := by
  intro a
  obtain ⟨z,hz⟩ := X.h0InWords.surjective (X.words.fragment.q a)
  have h := (X.wordArrow_natural₀ Y f z).symm.trans (hφ z)
  rw [hz] at h
  exact h

theorem wordArrow_kernel_bijective (h : Function.Bijective (f.onRaw (-1))) :
    Function.Bijective (X.wordArrow Y f).strict.onKernel :=
  (X.wordArrow Y f).kernel_bijective (Arrow.bij_of_coordinates
    X.hMinusInWords.toEquiv Y.hMinusInWords.toEquiv _ _
    (X.wordArrow_naturalMinus Y f) h)

variable {C D M N : Type*} [CommRing C] [CommRing D]
  [AddCommGroup M] [Module k M] [Module C M] [SMulCommClass C k M]
  [AddCommGroup N] [Module k N] [Module D N] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C X.words.fragment.H0 M} {b : FixedPhi.Actions k D Y.words.fragment.H0 N}
  {u : X.words.fragment.extension.Choice} {v : Y.words.fragment.extension.Choice}
  (cx : Coefficients X.words.fragment.extension u a)
  (cy : Coefficients Y.words.fragment.extension v b)

/-- Actual ordinary dg arrows give the balanced-word first comparison
with the original φ, including the degree −1 coefficient arrow. -/
def fixedWordFirst (h : Function.Bijective (f.onRaw (-1)))
    {φ : X.words.fragment.H0 ≃ₐ[k] Y.words.fragment.H0}
    (hφ : ∀ q, Y.h0InWords (f.onRaw 0 q) = φ (X.h0InWords q)) :
    FirstIso (TwoTerm.minimal cx u) (TwoTerm.minimal cy v) :=
  (X.wordArrow Y f).strict.canonicalEdge cx cy (X.wordArrow_over Y f hφ)
    (cy.e.bijective.comp ((X.wordArrow_kernel_bijective Y f h).comp cx.e.symm.bijective)) u v

theorem fixedWordFirst_h0 (h : Function.Bijective (f.onRaw (-1)))
    {φ : X.words.fragment.H0 ≃ₐ[k] Y.words.fragment.H0}
    (hφ : ∀ q, Y.h0InWords (f.onRaw 0 q) = φ (X.h0InWords q)) :
    (X.fixedWordFirst Y f cx cy h hφ).h0 = φ := rfl

end Data
end HigherReconstruction.HAdjoin
end

#print axioms HigherReconstruction.HAdjoin.Data.signed_mul
#print axioms HigherReconstruction.HAdjoin.Data.cutModel
#print axioms HigherReconstruction.HAdjoin.Data.cut_zero_piece
#print axioms HigherReconstruction.HAdjoin.Data.toGood
#print axioms HigherReconstruction.HAdjoin.Data.fromGood
#print axioms HigherReconstruction.HAdjoin.Data.words_inverse₁
#print axioms HigherReconstruction.HAdjoin.Data.words_inverse₂
#print axioms HigherReconstruction.HAdjoin.Data.cutBalanced
#print axioms HigherReconstruction.HAdjoin.Data.cutBalanced_inv
#print axioms HigherReconstruction.HAdjoin.Data.cutBalanced_bd
#print axioms HigherReconstruction.HAdjoin.Data.cutH0
#print axioms HigherReconstruction.HAdjoin.Data.cutHminus
#print axioms HigherReconstruction.HAdjoin.Data.wordArrow
#print axioms HigherReconstruction.HAdjoin.Data.wordArrow_natural₀
#print axioms HigherReconstruction.HAdjoin.Data.wordArrow_naturalMinus
#print axioms HigherReconstruction.HAdjoin.Data.wordArrow_over
#print axioms HigherReconstruction.HAdjoin.Data.wordArrow_kernel_bijective
#print axioms HigherReconstruction.HAdjoin.Data.fixedWordFirst_h0

