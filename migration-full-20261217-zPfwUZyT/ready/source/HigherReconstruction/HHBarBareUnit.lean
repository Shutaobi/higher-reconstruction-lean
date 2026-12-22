import HigherReconstruction.HHBarBareTarget

/-!
# §4: the Maurer–Cartan error on a specified occurrence of the unit

A nonzero summand of the quadratic term forces the block which contains
the marked unit to be a singleton. This argument works even when other
units occur and over fields of any characteristic.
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


private theorem sum_once {I V : Type*} [AddCommGroup V] (F : I → V) {l : List I} (nd : l.Nodup)
    (i : I) (mem : i ∈ l) (zero : ∀ j ∈ l, j ≠ i → F j = 0) :
    (l.map F).sum = F i := by
  induction l with
  | nil => simp at mem
  | cons j l ih =>
    obtain ⟨hj,nd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with h|h
    · subst j
      have z : (l.map F).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
        exact zero x (List.mem_cons_of_mem _ hx) (by intro e; exact hj (e ▸ hx))
      rw [z, add_zero]
    · have ne : j ≠ i := by intro e; exact hj (e.symm ▸ h)
      rw [zero j List.mem_cons_self ne, zero_add, ih nd' h]
      exact fun x hx => zero x (List.mem_cons_of_mem _ hx)


theorem at_unit {L : Words k I →ₗ[k] Q} (u : Unital N.u L)
    (m : N.d₁ = 0) (l r : List I) :
    L (N.b (word (l++N.u::r))) =
      (if !l.isEmpty then koszulSign k (degree N.g l) • L (word (l++r)) else 0) +
      (if !r.isEmpty then -(koszulSign k (degree N.g l) • L (word (l++r))) else 0) := by
  let e := (Module.Free.chooseBasis k Q).repr
  let ψ := e.toLinearMap.comp L
  have norm : Normalized N.u (fun w => ψ (word w)) := by
    intro w hw len
    simp [ψ,u.higher w hw len]
  have unit : UnitOps N.g N.u N.m :=
    ⟨N.unitGrade,minimal_letters N m,N.unitLeft,N.unitRight,N.unitHigher⟩
  have tm : BarVariation.taylor (fun w => ψ (word w)) = ψ := by
    apply ext_word
    intro w
    rw [taylor_word]
    cases w with
    | nil => simp [ψ,u.nil]
    | cons => rfl
  apply e.injective
  change ψ (insertionBar N.g N.m (word (l++N.u::r))) = _
  have a := source_unit_projection _ _ _ _ norm unit l r
  rw [tm] at a
  rw [a]
  simp only [ψ,LinearMap.comp_apply,LinearEquiv.coe_coe,map_add,apply_ite e,map_smul,
    map_zero,map_neg]

private theorem unit_split {L : Words k I →ₗ[k] Q} {u : I} (a : Unital u L)
    {l r x y : List I} (eq : x ++ y = l ++ u::r)
    (hx : L (word x) ≠ 0) (hy : L (word y) ≠ 0) :
    (l = [] ∧ x = [u] ∧ y = r) ∨ (r = [] ∧ x = l ∧ y = [u]) := by
  rcases List.append_eq_append_iff.mp eq with ⟨t,el,ey⟩|⟨t,ex,er⟩
  · subst y
    have small : ¬ 2 ≤ (t++u::r).length := fun h => hy (a.higher _ (by simp) h)
    rw [List.length_append,List.length_cons] at small
    have zt : t = [] := List.length_eq_zero_iff.mp (by omega)
    have zr : r = [] := List.length_eq_zero_iff.mp (by omega)
    right
    simp_all
  · cases t with
    | nil =>
      simp only [List.append_nil,List.nil_append] at ex er
      subst x y
      have small : ¬ 2 ≤ (u::r).length := fun h => hy (a.higher _ (by simp) h)
      have zr : r = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at small;omega)
      exact Or.inr ⟨zr,rfl,by rw [zr]⟩
    | cons b t =>
      rw [List.cons_append] at er
      obtain ⟨rfl,rfl⟩ := List.cons.inj er
      subst x
      have small : ¬ 2 ≤ (l++u::t).length := fun h => hx (a.higher _ (by simp) h)
      simp only [List.length_append,List.length_cons] at small
      have zt : t = [] := List.length_eq_zero_iff.mp (by omega)
      have zl : l = [] := List.length_eq_zero_iff.mp (by omega)
      left
      simp [zt,zl]

theorem quad_unit {L : Words k I →ₗ[k] Q} (a : Unital N.u L)
    (l r : List I) :
    quadratic N.g L (word (l++N.u::r)) =
      (if !l.isEmpty then koszulSign k (degree N.g l) • L (word (l++r)) else 0) +
      (if !r.isEmpty then -(koszulSign k (degree N.g l) • L (word (l++r))) else 0) := by
  rw [quadratic_word]
  let t := fun p : List I × List I =>
    koszulSign k (degree N.g p.1) • (L (word p.1) * L (word p.2))
  have zero (p : List I × List I) (hp : p ∈ splits (l++N.u::r))
      (hl : l = [] → p ≠ ([N.u],r)) (hr : r = [] → p ≠ (l,[N.u])) : t p = 0 := by
    rcases p with ⟨x,y⟩
    by_cases hx : L (word x) = 0
    · simp [t,hx]
    by_cases hy : L (word y) = 0
    · simp [t,hy]
    rcases unit_split a (mem_splits.mp hp) hx hy with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
    · exact (hl e rfl).elim
    · exact (hr e rfl).elim
  cases l with
  | nil =>
    cases r with
    | nil => simp [splits,a.nil]
    | cons b r =>
      have e := sum_once t (splits_nodup ([]++N.u::b::r)) ([N.u],b::r)
        (mem_splits.mpr rfl) (fun p hp ne => zero p hp (fun _ => ne) (by simp))
      rw [e]
      simp [t,a.unit,N.unitGrade,degree,koszulSign]
  | cons b l =>
    cases r with
    | nil =>
      have e := sum_once t (splits_nodup ((b::l)++[N.u])) (b::l,[N.u])
        (mem_splits.mpr rfl) (fun p hp ne => zero p hp (by simp) (fun _ => ne))
      rw [e]
      simp [t,a.unit]
    | cons j r =>
      have e : ((splits ((b::l)++N.u::j::r)).map t).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
        exact zero p hp (by simp) (by simp)
      rw [e]
      simp

def flaw (X : AlgebraDG k) (N : Model k I R) (B₀ : Words k I →ₗ[k] X.T) :=
  quadratic N.g B₀ - X.d.comp B₀ - B₀.comp N.b

theorem dg_one (X : AlgebraDG k) : X.d 1 = 0 := by
  have e := X.valid.leibniz X.valid.unit 1
  rw [one_mul,mul_one,one_mul,sign_zero,one_smul] at e
  exact add_left_cancel ((add_zero (X.d 1)).trans e) |>.symm

theorem flaw_kills {B₀ : Words k I →ₗ[k] X.T} (a : Unital N.u B₀) (m : N.d₁ = 0) :
    Kills N.u (flaw X N B₀) := by
  intro w hw
  have d : X.d (B₀ (word w)) = 0 := by
    match w with
    | [] => contradiction
    | [x] =>
      have e : N.u = x := by simpa using hw
      rw [← e,a.unit,dg_one]
    | x::y::w => rw [a.higher _ hw (by simp),map_zero]
  rw [flaw,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,d,sub_zero]
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hw
  rw [quad_unit a,at_unit a m,sub_self]

#print axioms flaw_kills
end HigherReconstruction.HHPrimitive.COS.Back

