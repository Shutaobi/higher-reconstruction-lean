import HigherReconstruction.HHBarBareRepair

/-!
# §4: simultaneous solution over all arities of an arbitrary dg target

No lower bound on the intermediate dg algebra. A compatible sequence
is constructed by recursion; each coefficient of its limit is obtained
from the solution at the arity of its word.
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


variable {A₀ : Words k I →ₗ[k] X.T} {V : Words k J →ₗ[k] X.T}
  (m : N.d₁ = 0) (ta : Taylor N X.W X.d A₀) (model : Presentation X D V)
  (a : Trial X N D)



namespace Trial

def initial (X : AlgebraDG k) (N : Model k I R) (D : Model k J S) :
    Trial X N D := by
  classical
  refine {
    f := fun w => if w = [N.u] then Finsupp.single D.u 1 else 0
    H := 0
    z := by simp
    g := ?_
    u := ?_
    zh := rfl
    gh := fun _ => Submodule.zero_mem _
    kh := fun _ _ => rfl }
  · intro w _ j hj
    by_cases eq : w = [N.u]
    · subst w
      simp only [if_true] at hj
      have e := ((Finsupp.mem_support_single j D.u (1:k)).mp hj).1
      simp [e,D.unitGrade,N.unitGrade,degree]
    · simp [eq] at hj
  · refine ⟨by simp,?_⟩
    intro w _ len
    have ne : w ≠ [N.u] := by intro q; simp [q] at len
    exact if_neg ne


abbrev coord (w : List I) := (a.f w,a.H (word w))

theorem realize (p : List I → Letters k J × X.T)
    (witness : ∀ w, ∃ b : Trial X N D, p w = b.coord w) :
    ∃ b : Trial X N D, ∀ w, b.coord w = p w := by
  choose s e using witness
  let h := Lift.extend k (fun w => (s w).H (word w))
  have eh (w : List I) : h (word w) = (s w).H (word w) := extend_word _ _
  let b : Trial X N D := ⟨fun w => (s w).f w,h,(s []).z,
    fun w hw j hj => (s w).g w hw j hj,
    ⟨(s [N.u]).u.unit,fun w hw l => (s w).u.higher w hw l⟩,
    (eh []).trans (s []).zh,fun w => by rw [eh]; exact (s w).gh w,
    fun w hw => (eh w).trans ((s w).kh w hw)⟩
  refine ⟨b,fun w => ?_⟩
  change ((s w).f w,h (word w)) = _
  rw [eh,e]

include m ta model in
theorem step (n : ℕ) (v : Fil (n+1) (a.gap A₀ V)) :
    ∃ b : Trial X N D, Fil (n+1+1) (b.gap A₀ V) ∧
      ∀ w : List I, w.length ≤ n → b.coord w = a.coord w := by
  obtain ⟨b,f,e,d⟩ := improve m ta model a (by omega) v
  refine ⟨b,f,fun w hw => Prod.ext (e w (by omega)) ?_⟩
  exact sub_eq_zero.mp (d w (by omega))

include m ta model in
theorem construct : ∃ b : Trial X N D, b.gap A₀ V = 0 := by
  obtain ⟨p,hp⟩ := coherent (fun n (b : Trial X N D) => Fil (n+1) (b.gap A₀ V)) coord
    ⟨initial X N D,Lift.Candidate.fil_one (gap_nil ta model _)⟩ (fun n b v => step m ta model b n v)
  obtain ⟨b,eb⟩ := realize (N:=N) (D:=D) p (fun w => by
    obtain ⟨a,_,e⟩ := hp w.length
    exact ⟨a,e w le_rfl⟩)
  refine ⟨b,ext_word (fun w => ?_)⟩
  change b.gap A₀ V (word w) = 0
  by_cases ne : w = []
  · rw [ne,gap_nil ta model b]
  obtain ⟨a,v,e⟩ := hp w.length
  have st : ∀ z : List I, z.length ≤ w.length → b.coord z = a.coord z :=
    fun z hz => (eb z).trans (e z hz)
  have sb (z : List I) (hz : z.length ≤ w.length) : b.f z = a.f z := congrArg Prod.fst (st z hz)
  have sk (z : List I) (hz : z.length ≤ w.length) :
      b.H (word z) = a.H (word z) := congrArg Prod.snd (st z hz)
  have fl : Fil w.length (b.H - a.H) := fun z hz => sub_eq_zero.mpr (sk z hz.le)
  rw [gap_change m ta model a b w ne (fun z hz => sb z hz.le) fl,
    sb w le_rfl,sk w le_rfl,sub_self,sub_self,map_zero,map_zero,map_zero,
    add_zero,sub_zero,v w (by omega)]

#print axioms step
#print axioms construct
end Trial
end HigherReconstruction.HHPrimitive.COS.Back

