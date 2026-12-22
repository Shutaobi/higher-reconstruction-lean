import HigherReconstruction.HHBarBareChange

/-!
# §4: aritywise inverse transport through a strict dg quasi-isomorphism

There are no restrictions on the amplitude of the intermediate target.
Both Taylor and homotopy arrays stabilize one word length at a time.
The final two equations are proved by comparing to a finite solution on
all words of length ≤ n, not by a convergence assertion about products.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.Back
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHBarMap
open DGSide DGSide.Lift
open scoped TensorProduct
universe u
variable {k I J R S Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] {N : Model k I R} {D : Model k J S}
  {X Y Z : AlgebraDG k}

namespace Approx
variable {A₀ : Words k I →ₗ[k] Y.T} (m : N.d₁ = 0) (ta : Taylor N Y.W Y.d A₀)
  (F : Edge X Y) (a : Approx X Y N)


def initial (X Y : AlgebraDG k) (N : Model k I R) : Approx X Y N := by
  classical
  let w (l : List I) : X.T := if l = [N.u] then 1 else 0
  refine ⟨Lift.extend k w,0,?_,?_,rfl,fun _ => Submodule.zero_mem _,fun _ _ => rfl⟩
  · refine ⟨by simp [extend_word,w],by simp [extend_word,w],?_⟩
    intro l _ len
    have ne : l ≠ [N.u] := by intro h; simp [h] at len
    rw [extend_word]
    exact if_neg ne
  · intro l
    rw [extend_word]
    by_cases e : l = [N.u]
    · subst l
      simpa [w,degree,N.unitGrade] using X.valid.unit
    · simp [w,e]

include ta in
theorem first : a.Good F A₀ 0 := by
  constructor
  · apply Lift.Candidate.fil_one
    simp [flaw,quadratic_word,splits,a.u.nil,b_empty]
  · apply Lift.Candidate.fil_one
    simp only [gap,residual,LinearMap.sub_apply,LinearMap.add_apply,conv_word,splits,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,(a.push_unit F).nil,ta.empty,a.z,
      LinearMap.mul_apply',mul_zero]
    simp [LinearMap.comp_apply,a.z,b_empty]

include m ta in
theorem step {n : ℕ} (v : a.Good F A₀ n) :
    ∃ b : Approx X Y N, b.Good F A₀ (n+1) ∧
      ∀ w : List I, w.length ≤ n → b.coord w = a.coord w := by
  choose x y gx gy norm rest solve using a.correction m ta F v
  let b : Approx X Y N := {
    B := a.B + Lift.extend k x
    K := a.K + Lift.extend k y
    u := {
      nil := by rw [LinearMap.add_apply,extend_word,(rest [] (by simp)).1,a.u.nil,add_zero]
      unit := by rw [LinearMap.add_apply,extend_word,(norm _ List.mem_cons_self).1,a.u.unit,add_zero]
      higher := by
        intro w hw len
        rw [LinearMap.add_apply,extend_word,(norm w hw).1,a.u.higher w hw len,add_zero] }
    g := by
      intro w
      rw [LinearMap.add_apply,extend_word]
      exact Submodule.add_mem _ (a.g w) (gx w)
    z := by rw [LinearMap.add_apply,extend_word,(rest [] (by simp)).2,a.z,add_zero]
    kg := by
      intro w
      rw [LinearMap.add_apply,extend_word]
      apply Submodule.add_mem _ (a.kg w)
      rw [add_zero]; exact gy w
    kh := by
      intro w hw
      rw [LinearMap.add_apply,extend_word,(norm w hw).2,a.kh w hw,add_zero] }
  have eb (w : List I) : b.B (word w) = a.B (word w) + x w := by
    change (a.B + Lift.extend k x) (word w) = _
    rw [LinearMap.add_apply,extend_word]
  have ek (w : List I) : b.K (word w) = a.K (word w) + y w := by
    change (a.K + Lift.extend k y) (word w) = _
    rw [LinearMap.add_apply,extend_word]
  have e (w : List I) (hw : w.length ≤ n) : b.coord w = a.coord w := by
    rw [coord,coord,eb,ek,(rest w (by omega)).1,(rest w (by omega)).2,add_zero,add_zero]
  have q (w : List I) (hw : w.length < n+1+1) :=
    a.simultaneous m ta F b (fun l hl => e l (by omega)) (eb w) (ek w) (solve w (by omega))
  exact ⟨b,⟨fun w hw => (q w hw).1,fun w hw => (q w hw).2⟩,e⟩

theorem realize (p : List I → X.T × Y.T)
    (witness : ∀ w, ∃ b : Approx X Y N, p w = b.coord w) :
    ∃ b : Approx X Y N, ∀ w, b.coord w = p w := by
  choose s e using witness
  let B := Lift.extend k (fun w => (p w).1)
  let K := Lift.extend k (fun w => (p w).2)
  have eb (w : List I) : B (word w) = (s w).B (word w) := by
    rw [show B = Lift.extend k (fun w => (p w).1) from rfl,extend_word,e]
    rfl
  have ek (w : List I) : K (word w) = (s w).K (word w) := by
    rw [show K = Lift.extend k (fun w => (p w).2) from rfl,extend_word,e]
    rfl
  let b : Approx X Y N := ⟨B,K,
    ⟨(eb []).trans (s []).u.nil,(eb [N.u]).trans (s _).u.unit,
      fun w hw l => (eb w).trans ((s w).u.higher w hw l)⟩,
    fun w => by rw [eb]; exact (s w).g w,
    (ek []).trans (s []).z,fun w => by rw [ek]; exact (s w).kg w,
    fun w hw => (ek w).trans ((s w).kh w hw)⟩
  refine ⟨b,fun w => ?_⟩
  change (B (word w),K (word w)) = _
  rw [eb,ek,e]
  rfl

include m ta in
theorem construct : ∃ b : Approx X Y N, flaw X N b.B = 0 ∧ b.gap F A₀ = 0 := by
  obtain ⟨p,hp⟩ := coherent (fun n b => Good F b A₀ n) coord
    ⟨initial X Y N,first ta F _⟩ (fun _ a v => step m ta F a v)
  obtain ⟨b,eb⟩ := realize (N:=N) p (fun w => by
    obtain ⟨a,_,e⟩ := hp w.length
    exact ⟨a,e w le_rfl⟩)
  have eq (w : List I) : flaw X N b.B (word w) = 0 ∧ b.gap F A₀ (word w) = 0 := by
    obtain ⟨a,v,e⟩ := hp w.length
    have st : ∀ z : List I, z.length ≤ w.length → b.coord z = a.coord z :=
      fun z hz => (eb z).trans (e z hz)
    have l : ∀ z : List I, z.length < w.length → b.coord z = a.coord z := fun z hz => st z hz.le
    have sb : b.B (word w) = a.B (word w) := congrArg Prod.fst (st w le_rfl)
    have sk : b.K (word w) = a.K (word w) := congrArg Prod.snd (st w le_rfl)
    rw [a.flaw_change m b l,a.gap_change m ta F b l,sb,sk,sub_self,sub_self,map_zero,map_zero,
      map_zero,add_zero,sub_zero,sub_zero,v.1 w (by omega),v.2 w (by omega)]
    exact ⟨rfl,rfl⟩
  exact ⟨b,ext_word (fun w => (eq w).1),ext_word (fun w => (eq w).2)⟩

#print axioms step
#print axioms construct
end Approx
end HigherReconstruction.HHPrimitive.COS.Back

