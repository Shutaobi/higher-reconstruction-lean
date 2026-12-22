import HigherReconstruction.OddRoofPolyTerms
import HigherReconstruction.OddRoofPolyFinite
/-! The four numerical equalities for a Schouten contraction give
both the shifted degree and the weight of every resulting term.
The wedge signs never need to be assumed noncancelling. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I]

theorem eta_split {s a : Finset (Option I)} (h : a ⊆ s) :
    eta a + eta (s \ a) = eta s := by
  by_cases ha : none ∈ a
  · simp [eta,ha,h ha]
  simp [eta,ha]

theorem eta_put {s : Finset (Option I)} {i : Option I} (h : i ∉ s) :
    eta (insert i s) = eta s + 1 - loss i := by
  cases i with
  | none => simp [eta,h,loss]
  | some j => simp [eta,loss]

theorem glue {s a : Finset (Option I)} {i : Option I}
    (ha : a ⊆ s) (hi : i ∉ s \ a)
    {u v r : ℤ} (hr : r = u+v) {g f e : I →₀ ℕ} (he : g + f = e) (W : ℕ) :
    deg s r = deg a u + deg (insert i (s \ a)) v ∧
    weight W s r e.degree =
      weight W a u (g+bumpOf i).degree + weight W (insert i (s \ a)) v f.degree := by
  have hc := Finset.card_sdiff_add_card_eq_card ha
  have hd : ((s \ a).card:ℤ) + a.card = s.card := by exact_mod_cast hc
  have hb : (bumpOf i).degree + g.degree + f.degree = (bumpOf i).degree + e.degree := by
    rw [← he,Finsupp.degree_add,add_assoc]
  have eq : (((g+bumpOf i).degree:ℤ)+f.degree) = e.degree + loss i := by
    rw [← loss_eq,Finsupp.degree_add,Nat.cast_add]
    omega
  have ht : theta a + theta (insert i (s \ a)) = theta s + loss i := by
    have hs := eta_split ha
    unfold theta
    rw [eta_put hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    omega
  constructor
  · unfold deg
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    omega
  unfold weight
  rw [hr,show (((g+bumpOf i).degree:ℤ)) = e.degree + loss i - f.degree by omega,
    show theta (insert i (s \ a)) = theta s + loss i - theta a by omega]
  ring

variable [Fintype I] {p q : Poly k I} {d b : ℤ}

theorem origins (z : Labels I) (W : ℕ) (hp : Grade d p) (hq : Grade b q)
    {j : Key I} (h : entry j (half z p q) ≠ 0) :
    ∃ x y : Key I, entry x p ≠ 0 ∧ entry y q ≠ 0 ∧
      deg j.s j.r = deg x.s x.r + deg y.s y.r ∧ wt W j = wt W x + wt W y := by
  obtain ⟨i,a,ha,ht⟩ := half_term z h
  obtain ⟨hi,u,v,hr,g,f,he,hg,hf⟩ := term_support hp hq ht
  exact ⟨⟨a,u,g+bumpOf i⟩,⟨insert i (j.s \ a),v,f⟩,hg,hf,glue ha hi hr he W⟩

theorem half_block (z : Labels I) (W : ℕ)
    {S T U : Key I → Prop} (hp : p ∈ block k d S) (hq : q ∈ block k b T)
    (pass : ∀ j x y, S x → T y → wt W j = wt W x + wt W y → U j) :
    half z p q ∈ block k (d+b) U := by
  have grade {v : Poly k I} {m : ℤ} {V : Key I → Prop} (hv : v ∈ block k m V) :
      Grade m v := by
    intro s r h
    by_contra ne
    apply h
    apply MvPowerSeries.ext
    intro e
    rw [map_zero]
    exact hv ⟨s,r,e⟩ (fun h => ne h.1)
  intro j hj
  by_contra h
  obtain ⟨x,y,hx,hy,hd,hw⟩ := origins z W (grade hp) (grade hq) h
  have sx := fits (d:=d) (S:=S) ⟨_,hp⟩ x hx
  have sy := fits (d:=b) (S:=T) ⟨_,hq⟩ y hy
  exact hj ⟨hd.trans (congrArg₂ (· + ·) sx.1 sy.1),pass _ _ _ sx.2 sy.2 hw⟩

#print axioms eta_split
#print axioms eta_put
#print axioms glue
#print axioms origins
#print axioms half_block
end HigherReconstruction.OddRoof.DiscChart.Weight
