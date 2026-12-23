import HigherReconstruction.PaperJoins.Sec075OriginalUndeletedSignedGeneratorCoefficients
import HigherReconstruction.GRRelabel
import HigherReconstruction.KYFormal

noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalOneVertex
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (wordDegree sumCuts sumCuts_congr)
open HigherReconstruction.Moser
open Ordinary Jacobi
open scoped Classical

universe u
variable {k I J A : Type u} [Field k] [Fintype J] [Ring A] [Algebra k A] [IsLocalRing A]
    {q : GradedQuiver I J} {W : Series k J}
    (G : Gamma q W) (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A)

/-- Coordinate permutation on all completed coefficients; neither side is the finite path algebra. -/
def originalArrays75 : ((gamma q).Path → k) ≃ₗ[k] ((gamma (bouquet J)).Path → k) where
  toFun x p := x ((paths G φ).symm p)
  invFun x p := x (paths G φ p)
  left_inv x := funext fun p => congrArg x ((paths G φ).symm_apply_apply p)
  right_inv x := funext fun p => congrArg x ((paths G φ).apply_symm_apply p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem array_at (x : (gamma q).Path → k) (p : (gamma q).Path) :
    originalArrays75 G φ x (paths G φ p) = x p :=
  congrArg x ((paths G φ).symm_apply_apply p)

private abbrev transportedGr := Carry.grading (originalArrays75 G φ) G.gr

private theorem support_at (y : (gamma (bouquet J)).Path → k) (n : ℤ) :
    y ∈ (transportedGr G φ).C n ↔ ∀ p, -(wordDegree (gamma (bouquet J)) p.arrows : ℤ) ≠ n → y p = 0 := by
  obtain ⟨x,rfl⟩ := (originalArrays75 G φ).surjective y
  refine (Carry.mem _ _ _ _).trans ((G.degree x n).trans ?_)
  constructor
  · intro h t ht
    obtain ⟨p,rfl⟩ := (paths G φ).surjective t
    exact (array_at G φ x p).trans (h p (by simpa only [wt] using ht))
  · intro h p hp
    exact (array_at G φ x p).symm.trans (h (paths G φ p) (by simpa only [wt] using hp))

private theorem direct_gr : DirectSum.IsInternal (part (transportedGr G φ)) :=
  internal (gamma (bouquet J)) _ (support_at G φ)

theorem originalTransport_d75 (x : (gamma q).Path → k) :
    (Carry.grading (originalArrays75 G φ) G.gr).d (originalArrays75 G φ x) =
      originalArrays75 G φ (G.gr.d x) :=
  Carry.conjugate_apply (originalArrays75 G φ) G.gr.d x

/-- Compare the actual decision procedures on the two coordinate sets; the
predicate need only be equivalent, and its decider need not be definitionally the same. -/
private theorem indicator_eq75 {α : Type*} {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    {x y : α} (h : P ↔ Q) : @ite α P dP x y = @ite α Q dQ x y := by
  cases dP with
  | isTrue hp =>
    cases dQ with
    | isTrue _ => rfl
    | isFalse hn => exact (hn (h.mp hp)).elim
  | isFalse hn =>
    cases dQ with
    | isTrue hq => exact (hn (h.mpr hq)).elim
    | isFalse _ => rfl

private theorem coord_monomial (v : I) (w : List (Letter I J)) :
    originalArrays75 G φ (monomial (gamma q) k v w) =
      monomial (gamma (bouquet J)) k PUnit.unit (w.map (letters G φ)) := by
  funext t
  obtain ⟨p,rfl⟩ := (paths G φ).surjective t
  rw [array_at]
  unfold monomial
  apply indicator_eq75
  have hs : p.start = v := Gamma.single G φ _ _
  have hs' : ((paths G φ) p).start = PUnit.unit := Subsingleton.elim _ _
  have ha : ((paths G φ) p).arrows = p.arrows.map (letters G φ) := rfl
  constructor
  · rintro ⟨_,h⟩
    exact ⟨hs',ha.trans (congrArg (List.map (letters G φ)) h)⟩
  · rintro ⟨_,h⟩
    exact ⟨hs,(map_back (letters G φ) p.arrows).symm.trans
      ((congrArg (List.map (letters G φ).symm) (ha.symm.trans h)).trans
        (map_back (letters G φ) w))⟩

private theorem full_at (x : (gamma q).Path → k) (v : I) (u : PUnit.{u+1}) (w : List (Letter I J)) :
    full (gamma (bouquet J)) (originalArrays75 G φ x) u (w.map (letters G φ)) =
      full (gamma q) x v w := by
  cases u
  unfold full
  rw [dif_pos (bouquet_composable _ _), dif_pos (comp_at G φ v w)]
  exact array_at G φ x ⟨v,w,comp_at G φ v w⟩

private theorem product_at (x y : (gamma q).Path → k) :
    originalArrays75 G φ (convolution (gamma q) x y) =
      convolution (gamma (bouquet J)) (originalArrays75 G φ x) (originalArrays75 G φ y) := by
  funext t
  obtain ⟨p,rfl⟩ := (paths G φ).surjective t
  rw [array_at]
  change sumCuts _ p.arrows = sumCuts _ ((paths G φ p).arrows)
  rw [cuts_forward G φ p]
  apply sumCuts_congr
  intro l r _
  exact congrArg₂ (fun (a b : k) => a*b) (full_at G φ x _ _ l).symm (full_at G φ y _ _ r).symm

private theorem rows_at : Rows (transportedGr G φ).d := by
  classical
  intro t
  obtain ⟨p,rfl⟩ := (paths G φ).surjective t
  obtain ⟨s,hs⟩ := G.continuous p
  refine ⟨s.image (paths G φ),?_⟩
  intro x y h
  obtain ⟨x,rfl⟩ := (originalArrays75 G φ).surjective x
  obtain ⟨y,rfl⟩ := (originalArrays75 G φ).surjective y
  simp only [originalTransport_d75,array_at]
  apply hs
  intro i hi
  simpa only [array_at] using h (paths G φ i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)

private theorem original_normal75 (G : Gamma q W) : Normal (bouquet J) W := by
  have hc : ∀ (w : List J) (v : PUnit.{u+1}), (bouquet J).Composable v w := by
    intro w
    induction w with
    | nil => intro _; trivial
    | cons a t ih => intro _; exact ⟨Subsingleton.elim _ _,ih _⟩
  intro n
  have h : cycles q k n ≤ cycles (bouquet J) k n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,_,hw,hm,rfl⟩
    exact Submodule.subset_span ⟨w,⟨PUnit.unit,hc w _,Subsingleton.elim _ _⟩,hw,hm,rfl⟩
  exact h (G.normal n)

/-- This is the original differential conjugated through the actual path bijection. -/
def originalBouquet75 : Gamma (bouquet J) W where
  gr := transportedGr G φ
  ambient := Carry.ambient (originalArrays75 G φ) G.ambient (direct_gr G φ)
  degree := support_at G φ
  normal := original_normal75 G
  continuous := rows_at G φ
  one := by
    intro t
    obtain ⟨p,rfl⟩ := (paths G φ).surjective t
    change originalArrays75 G φ G.ambient.unit (paths G φ p) = _
    rw [array_at,G.one]
    apply indicator_eq75
    change (p.arrows = []) ↔ (p.arrows.map (letters G φ) = [])
    simp
  product := by
    intro x y
    obtain ⟨x,rfl⟩ := (originalArrays75 G φ).surjective x
    obtain ⟨y,rfl⟩ := (originalArrays75 G φ).surjective y
    apply (Carry.mul_apply (originalArrays75 G φ) G.ambient x y).trans
    rw [G.product,product_at]
  d_vertex := by
    rintro ⟨⟩
    have h := coord_monomial G φ (vtx G φ) []
    change originalArrays75 G φ (monomial (gamma q) k (vtx G φ) []) =
      monomial (gamma (bouquet J)) k PUnit.unit [] at h
    rw [←h,originalTransport_d75,G.d_vertex,map_zero]
  d_original := by
    intro a
    have h := coord_monomial G φ (q.src a) [original a]
    change originalArrays75 G φ (monomial (gamma q) k (q.src a) [original a]) =
      monomial (gamma (bouquet J)) k PUnit.unit [original a] at h
    change (transportedGr G φ).d (monomial (gamma (bouquet J)) k PUnit.unit [original a]) = 0
    rw [←h,originalTransport_d75,G.d_original,map_zero]
  d_reverse := by
    intro a
    have h := coord_monomial G φ (q.dst a) [reverse a]
    change originalArrays75 G φ (monomial (gamma q) k (q.dst a) [reverse a]) =
      monomial (gamma (bouquet J)) k PUnit.unit [reverse a] at h
    change (transportedGr G φ).d (monomial (gamma (bouquet J)) k PUnit.unit [reverse a]) = _
    rw [←h,originalTransport_d75]
    funext t
    obtain ⟨p,rfl⟩ := (paths G φ).surjective t
    exact (array_at G φ _ p).trans (reverse_d_at G φ a p)
  d_time := by
    rintro ⟨⟩
    have h := coord_monomial G φ (vtx G φ) [time (vtx G φ)]
    change originalArrays75 G φ (monomial (gamma q) k (vtx G φ) [time (vtx G φ)]) =
      monomial (gamma (bouquet J)) k PUnit.unit [time PUnit.unit] at h
    rw [←h,originalTransport_d75]
    funext t
    obtain ⟨p,rfl⟩ := (paths G φ).surjective t
    exact (array_at G φ _ p).trans (time_d_at G φ (vtx G φ) p)

/-- Carry.arrow is the native ordinary dg quasi-isomorphism, with this very ambient as target. -/
def originalBouquetArrow75 : DG.Arrow G.dg (originalBouquet75 G φ).dg :=
  Carry.arrow (originalArrays75 G φ) G.ambient (direct_gr G φ)

#print axioms originalTransport_d75
#print axioms originalBouquet75
#print axioms originalBouquetArrow75
end HigherReconstruction.PCDual.GZ.OriginalOneVertex

namespace HigherReconstruction.PCDual.GZ.Jacobi.Extension
open HigherReconstruction.CompletedFiltration HigherReconstruction.CompletedQuotient
open HigherReconstruction.Moser Ordinary Weights
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open scoped Classical
variable {k I J I' J' L A : Type} [Field k] [Fintype J] [Fintype J'] [Fintype L]
    [Ring A] [Algebra k A] [IsLocalRing A]
    {q : GradedQuiver I J} {q' : GradedQuiver I' J'} {W : Series k J} {W' : Series k J'}

def originalUndeletedModel75 (G : Gamma q W) (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A) : Model G.dg :=
  ⟨J,inferInstance,W,OriginalOneVertex.originalBouquet75 G φ,
    ⟨.fwd (.nil _) (OriginalOneVertex.originalBouquetArrow75 G φ)⟩⟩

theorem originalUndeletedRecognition75 [CharZero k]
    (ρ : MinPres k L A) {w : L → ℕ} (pos : ∀ l, 0 < w l)
    (hom : Homogeneous w (Chain.kernel ρ)) (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (G : Gamma q W) (G' : Gamma q' W')
    (φ : (Coh.algebra G.dg).carrier.T ≃ₐ[k] A) (φ' : (Coh.algebra G'.dg).carrier.T ≃ₐ[k] A) :
    ∃ (z : DG.Zigzag G.dg G'.dg) (σ : A ≃ₐ[k] A), ∀ x, σ (φ x) = φ' (Coh.along z x) :=
  identifies_algebraic ρ pos hom ch nul (originalUndeletedModel75 G φ) (originalUndeletedModel75 G' φ') φ φ'

#print axioms originalUndeletedModel75
#print axioms originalUndeletedRecognition75
end HigherReconstruction.PCDual.GZ.Jacobi.Extension
end