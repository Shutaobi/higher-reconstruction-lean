import HigherReconstruction.PeifferCountStep
import HigherReconstruction.DiagonalSelectedTwArrowMaps

/-!
§3.2: direction-sensitive A∞ transport on the actual presented dg models.
The two gradings are the integer, suspended gradings; columns at n
are cochains in original degree n+1.
-/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect Characteristic.Unfold DiagonalEnriched
open DiagonalTower
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 190000
variable {k A B L : Type} [Field k] {g : A → ℤ} {h : B → ℤ} {i : L → ℤ}
  {r : Ops k A} {s : Ops k B} {m : Ops k L}
namespace Via
open Characteristic Characteristic.DiagonalBar
open Characteristic.K.HExt
variable {D E : DiagonalDGA.Algebra.{0,0} k}
    (P : Presented D g r) (Q : Presented E h s)
    (F : DiagonalDGA.Morphism (RingHom.id k) D E)

theorem cycle_iff (n : ℤ) (x : D.c.X n) :
    unary r (P.code n x) = 0 ↔ D.c.d n x = 0 := by
  rw [P.diff_code]
  constructor
  · intro e
    exact encode_injective P (n+1) (e.trans (map_zero _).symm)
  · intro e
    rw [e,map_zero]

/-- The quasi-isomorphism is checked on every actual integer fibre.
A representative ξ has weight n and original cochain degree n+1.
The lift delivered by Quasi.lift has the opposite sign convention
for its boundary correction. -/
theorem quasi (q : Quasi F.f) : (edge P Q F).IsoH := by
  have j : Quasi (DiagonalBar.Frame.chainOf F) := ⟨q.lift,q.detect⟩
  constructor
  · intro n x hx dx y hy ey
    obtain ⟨a,rfl⟩ := decode P (n+1) (x:=x) (by rw [add_sub_cancel_right];exact hx)
    obtain ⟨b,rfl⟩ := decode Q n hy
    rw [first,at_code,Q.diff_code] at ey
    obtain ⟨c,hc⟩ := j.detect n a ((cycle_iff P (n+1) a).mp dx)
      ⟨b,encode_injective Q (n+1) ey.symm⟩
    exact ⟨P.code n c,P.weights c,by rw [P.diff_code,hc]⟩
  · intro n y hy dy
    obtain ⟨b,rfl⟩ := decode Q (n+1) (x:=y) (by rw [add_sub_cancel_right];exact hy)
    obtain ⟨a,ha,c,hc⟩ := j.lift n b ((cycle_iff Q (n+1) b).mp dy)
    refine ⟨P.code (n+1) a,?_,(cycle_iff P (n+1) a).mpr ha,
      Q.code n (-c),Q.weights (-c),?_⟩
    · simpa only [add_sub_cancel_right] using P.weights a
    · rw [first,at_code,Q.diff_code,map_neg,map_neg,← hc,map_add]
      abel

end Via

/-- The only external input in crossing an arrow, in its original
frames: an A∞ morphism in the reverse direction with a right
homotopy inverse at the level of unary cohomology classes.
No minimal source and no transport through chains is mentioned. -/
def Backwards (k : Type) [Field k] : Prop :=
  ∀ {D E : DiagonalDGA.Algebra.{0,0} k} {A B : Type} {g : A → ℤ} {h : B → ℤ}
    {r : Ops k A} {s : Ops k B}
    (P : Presented D g r) (Q : Presented E h s)
    (F : DiagonalDGA.Morphism (RingHom.id k) D E), Quasi F.f →
      ∃ v : Columns h s g r, (Via.edge P Q F).RightH v

theorem Backwards.crossing (z : Backwards k) : Crossing.{0,0} k := by
  intro D E A B g h r s P Q F q L i m _
  obtain ⟨v,hv⟩ := z P Q F q
  exact (Via.edge P Q F).both (Via.quasi P Q F q) v hv

#print axioms Via.cycle_iff
#print axioms Via.quasi
#print axioms Backwards.crossing
end HigherReconstruction.ContactDescent.Small.Bridge
end

/-!
§3.2: direction-sensitive A∞ transport on the actual presented dg models.
The two gradings are the integer, suspended gradings; columns at n
are cochains in original degree n+1.
-/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect Characteristic.Unfold DiagonalEnriched
open DiagonalTower
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 190000
variable {k A B L : Type} [Field k] {g : A → ℤ} {h : B → ℤ} {i : L → ℤ}
  {r : Ops k A} {s : Ops k B} {m : Ops k L}

/-- Keller §3.7(b), used only in the needed direction. No prescribed
minimal source, uniqueness, transport of a third model, or Koszul
data occur as hypotheses. The quasi-inverse need only be a right
inverse on cohomology. -/
def Reversal (k : Type) [Field k] : Prop :=
  ∀ {A B : Type} {g : A → ℤ} {h : B → ℤ} {r : Ops k A} {s : Ops k B},
    Target g r → Target h s → ∀ (u : Columns g r h s), u.IsoH →
    ∃ v : Columns h s g r, u.RightH v

theorem as_target {D : DiagonalDGA.Algebra.{0,0} k} (P : Presented D g r) :
    Target g r := by
  refine ⟨P.zero,?_,P.bar_square⟩
  rw [← P.forms]
  exact P.strict.grade

theorem Reversal.for_arrow (z : Reversal k) : Backwards k := by
  intro D E A B g h r s P Q F q
  exact z (as_target P) (as_target Q) _ (Via.quasi P Q F q)

namespace PositiveOnly

/-- Plain imposes no convention on its zero-ary row. Only nonempty
blocks contribute to the uncurved coderivation. -/
def reset (r : Ops k A) : Ops k A
  | [] => 0
  | x::w => r (x::w)

theorem same (r : Ops k A) (w : List A) (ne : w ≠ []) : reset r w = r w := by
  cases w with
  | nil => contradiction
  | cons => rfl

theorem bar (g : A → ℤ) (r : Ops k A) :
    insertionBar g (reset r) = insertionBar g r := by
  apply HHBarMap.ext_word
  intro w
  rw [insertionBar_word,insertionBar_word]
  congr 1
  apply List.map_congr_left
  rintro ⟨l,b,t⟩ hb
  have ne := (mem_insertionSites.mp hb).2
  simp only [insertAt,same r b ne]

theorem zero (a : Plain g r) (x : Letters k A) : unary (reset r) x = 0 := by
  have e : unary (reset r) = 0 := by
    apply HHBarMap.ext_letter
    intro b
    rw [unary_single,LinearMap.zero_apply]
    exact a.zero b
  rw [e,LinearMap.zero_apply]

theorem valid (a : Plain g r) : Target g (reset r) := by
  refine ⟨rfl,?_,by rw [bar];exact a.square⟩
  intro w b hb
  cases w with
  | nil => simp [reset] at hb
  | cons => exact a.grade _ _ hb

def ready (p : ToTarget g r h s) : Columns g (reset r) h s :=
  ⟨p.f,p.empty,p.grade,by rw [bar];exact p.chain⟩

theorem exactness (a : Plain g r) (p : ToTarget g r h s) : (ready p).IsoH := by
  constructor
  · intro n x hx _ y hy e
    have ex := (p.qi n).reflect x hx y hy e
    exact ⟨0,Submodule.zero_mem _,ex.trans (map_zero _).symm⟩
  · intro n y hy dy
    obtain ⟨x,hx,z,hz,e⟩ := (p.qi n).onto y hy dy
    exact ⟨x,hx,zero a x,z,hz,e⟩

#print axioms Reversal.for_arrow
#print axioms bar
#print axioms valid
#print axioms exactness
end PositiveOnly
end HigherReconstruction.ContactDescent.Small.Bridge
end

/-!
§3.2: direction-sensitive A∞ transport on the actual presented dg models.
The two gradings are the integer, suspended gradings; columns at n
are cochains in original degree n+1.
-/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect Characteristic.Unfold DiagonalEnriched
open DiagonalTower
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 190000
variable {k A B L : Type} [Field k] {g : A → ℤ} {h : B → ℤ} {i : L → ℤ}
  {r : Ops k A} {s : Ops k B} {m : Ops k L}

open Characteristic Characteristic.DiagonalBar Characteristic.StrictDG
namespace PositiveOnly

theorem by_degree (p : ToTarget i m h s) (n : ℤ) (x : Letters k L) :
    cut h n (unary p.f x) = unary p.f (cut i n x) := by
  have e : ∀ {a : ℤ} {y}, Grade i a y → Grade h (a+0) (unary p.f y) := by
    intro a y hy
    rw [add_zero]
    exact fiber_iff.mp ((ready p).letters (fiber_iff.mpr hy))
  simpa only [add_zero] using cut_natural (g:=i) (h:=h) (unary p.f) 0 e n x

theorem bij (b : Plain h s) (p : ToTarget i m h (reset s)) :
    Function.Bijective (unary p.f) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x ex
    ext a
    have q := (p.qi (i a)).reflect _ (fiber_iff.mpr (cut_grade i (i a) x))
      0 (Submodule.zero_mem _) (by rw [← by_degree,ex,map_zero,map_zero])
    have e := DFunLike.congr_fun q a
    rwa [cut_apply,if_pos rfl] at e
  · intro y
    change y ∈ LinearMap.range (unary p.f)
    rw [← Finsupp.sum_single y,Finsupp.sum]
    apply Submodule.sum_mem
    intro a _
    obtain ⟨x,_,z,_,e⟩ := (p.qi (h a)).onto _ (fiber_iff.mpr (atom_grade h a))
      (zero b _)
    have t : Finsupp.single a 1 ∈ LinearMap.range (unary p.f) :=
      ⟨x,by rw [zero b,add_zero] at e; exact e⟩
    simpa using (LinearMap.range (unary p.f)).smul_mem (y a) t

end PositiveOnly

/-- The input minimal maps meet over one and the same actual target.
Reverse only the second one. The resulting first coefficient is
bijective on all letters by the level calculation, not by choice
of an unrelated isomorphism of graded spaces. -/
theorem Reversal.uniqueness (z : Reversal k) : Uniqueness.{0,0} k := by
  intro L R C g h j r s t _ b c p q
  let u := PositiveOnly.ready q
  have e := PositiveOnly.exactness b q
  obtain ⟨v,a⟩ := z (PositiveOnly.valid b) c u e
  let w := v.post (u.reverse e v a) p
  refine ⟨w.f,w.grade,PositiveOnly.bij b w,?_⟩
  rw [← PositiveOnly.bar h s]
  exact w.chain

theorem Reversal.two_uses (z : Reversal k) :
    Crossing.{0,0} k ∧ Uniqueness.{0,0} k :=
  ⟨Backwards.crossing (Reversal.for_arrow z),z.uniqueness⟩

#print axioms PositiveOnly.by_degree
#print axioms PositiveOnly.bij
#print axioms Reversal.uniqueness
#print axioms Reversal.two_uses
end HigherReconstruction.ContactDescent.Small.Bridge
end
