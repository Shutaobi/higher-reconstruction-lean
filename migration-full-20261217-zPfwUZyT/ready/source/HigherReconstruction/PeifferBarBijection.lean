import HigherReconstruction.PeifferBarIso

/-!
# No loss of data: the fixed-φ comparison is a bijection of actual witnesses

The inverse Taylor array is determined uniquely from the forward one.
Both arrays have zero empty-word coefficient. Mixed binary components
and all higher components of the forward array vanish by weight.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]


open TwoTerm
open HigherReconstruction.HHPrimitive.Rebase
namespace Fixed
variable {A B M N C D : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {x : a.cycles} {y : b.cycles}
  {P : Chart k A M} {Q : Chart k B N} {φ : A ≃ₐ[k] B}
  (e : Iso φ (source P a x) (source Q b y))


theorem killed (i j : P.Idx) (h : degree P.g [i,j] < -2) : e.f [i,j] = 0 := by
  apply Finsupp.ext
  intro z
  rw [Finsupp.zero_apply]
  by_contra nz
  have g : Q.g z = degree P.g [i,j] := e.gr _ (by simp) z (Finsupp.mem_support_iff.mpr nz)
  have lo := Q.two z
  omega

theorem restore_array : (arrow P Q (ofIso e)).f = e.f := by
  funext w
  change Coeff.raw P Q (coeff (ofIso e)) w = _
  match w with
  | [] => exact e.e.symm
  | [i] =>
    apply Q.ev.injective
    rw [Coeff.raw,LinearEquiv.apply_symm_apply,← Decode.first_base,first_pair]
    rfl
  | [i,j] =>
    apply Q.ev.injective
    rw [Coeff.raw,LinearEquiv.apply_symm_apply]
    change two (ofIso e) (P.elt i) (P.elt j) = Q.ev (e.f [i,j])
    rw [two_apply]
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have z := Decode.second_odd P Q e.f e.gr (.inl i) (.inl j)
        rw [Decode.second_base] at z
        rw [P.elt_left,P.elt_left]
        apply Prod.ext z.symm
        change targetPair e (φ (P.e i)) (φ (P.e j)) = _
        simp only [targetPair,AlgEquiv.symm_apply_apply,G_base]
      | inr j =>
        rw [killed e _ _ (by simp [Chart.g,degree])]
        simp [ofIso,Chart.elt_right,targetPair]
    | inr i =>
      have h := (P.two j).2
      rw [killed e _ _ (by
        change -2 + (P.g j + (0:ℤ)) < -2
        omega)]
      simp [ofIso,Chart.elt_right,targetPair]
  | i::j::l::r =>
    rw [Decode.later P Q e.f e.gr _ (by simp)]
    cases r <;> simp [Coeff.raw,coeff]

theorem iso_ext {e' : Iso φ (source P a x) (source Q b y)} (h : e.f = e'.f) : e = e' := by
  have eq : expand e.g = expand e'.g := by
    calc
      _ = (expand e.g).comp ((expand e'.f).comp (expand e'.g)) := by rw [e'.inv',LinearMap.comp_id]
      _ = _ := by rw [← h,← LinearMap.comp_assoc,e.inv,LinearMap.id_comp]
  have hg : e.g = e'.g := by
    have t := congrArg (fun L => corestrict.comp L) eq
    simp only [corestrict_expand] at t
    funext w
    have s := LinearMap.congr_fun t (word w)
    rw [taylor_word,taylor_word] at s
    cases w with
    | nil => exact e.e'.trans e'.e'.symm
    | cons _ _ => exact s
  cases e
  cases e'
  dsimp at h hg
  subst_vars
  rfl

theorem first_ext {f g : FixedPhi.FirstIso x y}
    (h : f.h0 = g.h0) (t : f.unary.e = g.unary.e) (u : f.binary = g.binary) : f = g := by
  rcases f with ⟨f₀,⟨f₁,h₁,h₂⟩,kf,f₂,nf,af⟩
  rcases g with ⟨g₀,⟨g₁,h₃,h₄⟩,kg,g₂,ng,ag⟩
  dsimp at h t u
  subst_vars
  rfl

theorem of_lift (f : FixedPhi.FirstIso x y)
    (i : Iso f.h0 (source P a x) (source Q b y))
    (hi : i.f = (arrow P Q f).f) : ofIso i = f := by
  refine first_ext (f:=ofIso i) (g:=f) rfl ?_ ?_
  · apply AddEquiv.ext
    intro m
    rw [← odd_exact,hi]
    change (Q.ev (unary (arrow P Q f).f (P.ev.symm (0,m)))).2 = _
    rw [unary_exact,LinearEquiv.apply_symm_apply]
    rfl
  · have eq : G i = (cochain f).compl₁₂ f.h0.toLinearMap f.h0.toLinearMap := by
      apply P.e.ext
      intro j
      apply P.e.ext
      intro l
      rw [G_base,hi]
      change (Q.ev (Coeff.raw P Q (coeff f) [.inl j,.inl l])).2 = _
      rw [Coeff.raw,LinearEquiv.apply_symm_apply,P.elt_left,P.elt_left]
      rfl
    funext r s
    change G i (f.h0.symm r) (f.h0.symm s) = _
    rw [eq]
    change f.binary (f.h0 (f.h0.symm r)) (f.h0 (f.h0.symm s)) = _
    rw [AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]

def equivalence (P : Chart k A M) (Q : Chart k B N) (φ : A ≃ₐ[k] B)
    (x : a.cycles) (y : b.cycles) :
    Iso φ (source P a x) (source Q b y) ≃ {f : FixedPhi.FirstIso x y // f.h0 = φ} :=
  Equiv.ofBijective (fun z => ⟨ofIso z,rfl⟩) (by
    constructor
    · intro i j h
      have h' : ofIso i = ofIso j := congrArg Subtype.val h
      exact iso_ext i (by rw [← restore_array i,← restore_array j,h'])
    · rintro ⟨f,rfl⟩
      obtain ⟨i,hi⟩ := lift_first P Q f
      exact ⟨i,Subtype.ext (of_lift f i hi)⟩)

#print axioms restore_array
#print axioms of_lift
#print axioms equivalence
end Fixed
end HigherReconstruction.PeifferBar

