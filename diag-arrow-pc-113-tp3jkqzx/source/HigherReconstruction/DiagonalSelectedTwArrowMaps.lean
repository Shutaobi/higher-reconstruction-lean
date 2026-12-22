import HigherReconstruction.PeifferCountExternal
import HigherReconstruction.HHBarElevCompose
import HigherReconstruction.HHBarQuotient
import HigherReconstruction.DiagonalStrictFrame
import HigherReconstruction.HHBarCharHExtUnaryConjugate
import HigherReconstruction.HHBarElevDG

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

/-- A suspended A∞ map, without a quasi-isomorphism assumption. -/
structure Columns (g : A → ℤ) (r : Ops k A) (h : B → ℤ) (s : Ops k B) where
  f : List A → Letters k B
  empty : f [] = 0
  grade : Graded g h f
  chain : (expand f).comp (insertionBar g r) = (insertionBar h s).comp (expand f)

namespace Columns
variable (u : Columns g r h s)

theorem letters {n : ℤ} {x : Letters k A} (hx : x ∈ Fiber k g n) :
    unary u.f x ∈ Fiber k h n := by
  apply combination_mem
  intro a ha
  apply fiber_iff.mpr
  intro b hb
  simpa [degree,fiber_iff.mp hx a ha] using u.grade [a] (by simp) b hb

theorem insert_primitive (g : A → ℤ) (r : Ops k A) :
    (insertionBar g r).comp letter = letter.comp (unary r) := by
  apply HHBarMap.ext_letter
  intro a
  rw [LinearMap.comp_apply,letter_single,one_smul,LinearMap.comp_apply,
    unary_single,insertionBar_word]
  have sites : insertionSites [a] = [([],[a],[])] := rfl
  simp [sites,insertAt,degree,koszulSign,word_nil]

theorem comm (x : Letters k A) : unary s (unary u.f x) = unary u.f (unary r x) := by
  have t : ((expand u.f).comp (insertionBar g r)).comp letter =
      ((insertionBar h s).comp (expand u.f)).comp letter :=
    congrArg (fun a => a.comp (letter (k:=k) (A:=A))) u.chain
  rw [LinearMap.comp_assoc,insert_primitive,← LinearMap.comp_assoc,Model.expand_letter,
    LinearMap.comp_assoc (insertionBar h s),Model.expand_letter,← LinearMap.comp_assoc,
    insert_primitive] at t
  have w := LinearMap.congr_fun t x
  have a : letter (unary s (unary u.f x)) = letter (unary u.f (unary r x)) := w.symm
  have z : ∀ y : Letters k B, corestrict (letter y) = y :=
    fun y => LinearMap.congr_fun Model.corestrict_letter_id y
  exact (z _).symm.trans ((congrArg corestrict a).trans (z _))

/-- The actual postcomposition. Read each coefficient directly on
the unreduced tensor coalgebra and prove equality also on the empty word. -/
def follow (p : ToTarget i m g r) : Columns i m h s where
  f := fun w => corestrict (expand u.f (expand p.f (word w)))
  empty := by
    change corestrict (expand u.f (expand p.f (word []))) = 0
    rw [word_nil,show expand p.f 1 = 1 from expand_empty _,
      show expand u.f 1 = 1 from expand_empty _]
    exact (corestrict_word []).trans rfl
  grade := by
    intro w _
    apply grade_core
    have e := expand_word_grade p.f i g p.grade w
    apply map_mem_of_single
    intro a ha
    have eq : degree g (FreeMonoid.toList a) = degree i w :=
      (Finsupp.mem_supported k _).mp e ha
    rw [← eq]
    exact expand_word_grade u.f g h u.grade (FreeMonoid.toList a)
  chain := by
    have one : ((expand u.f).comp (expand p.f)) 1 = 1 := by
      rw [LinearMap.comp_apply,show expand p.f 1 = 1 from expand_empty _]
      exact expand_empty _
    have ex : expand (fun w => corestrict (expand u.f (expand p.f (word w)))) =
        (expand u.f).comp (expand p.f) := by
      apply coal_eq (expand_is_coalgebra _)
        (BarMarked.Coal.comp (expand_is_coalgebra p.f) (expand_is_coalgebra u.f))
        (expand_empty _) one
      intro w
      rw [← LinearMap.comp_apply,corestrict_expand,taylor_word]
      cases w with
      | nil =>
        change 0 = corestrict (((expand u.f).comp (expand p.f)) (word []))
        rw [word_nil,one]
        exact ((corestrict_word (k:=k) (A:=B) []).trans rfl).symm
      | cons => rfl
    rw [ex,LinearMap.comp_assoc,p.chain,← LinearMap.comp_assoc,u.chain,LinearMap.comp_assoc]

theorem follow_first (p : ToTarget i m g r) (x : Letters k L) :
    unary (u.follow p).f x = unary u.f (unary p.f x) := by
  suffices e : unary (u.follow p).f = (unary u.f).comp (unary p.f) from
    LinearMap.congr_fun e x
  apply HHBarMap.ext_letter
  intro a
  rw [unary_single,LinearMap.comp_apply,unary_single]
  change corestrict (expand u.f (expand p.f (word [a]))) = _
  rw [expand_singleton]
  have v : expand u.f (letter (p.f [a])) = letter (unary u.f (p.f [a])) :=
    LinearMap.congr_fun (Model.expand_letter u.f) (p.f [a])
  rw [v]
  exact LinearMap.congr_fun Model.corestrict_letter_id _

#print axioms letters
#print axioms insert_primitive
#print axioms comm
#print axioms follow
#print axioms follow_first
end Columns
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

namespace Columns
variable (u : Columns g r h s)

/-- Bijectivity only on homogeneous cohomology: no chosen inverses. -/
structure IsoH : Prop where
  detect : ∀ (n : ℤ) (x : Letters k A), x ∈ Fiber k g n → unary r x = 0 →
    ∀ y ∈ Fiber k h (n-1), unary u.f x = unary s y →
      ∃ z ∈ Fiber k g (n-1), x = unary r z
  lift : ∀ (n : ℤ) (y : Letters k B), y ∈ Fiber k h n → unary s y = 0 →
    ∃ x ∈ Fiber k g n, unary r x = 0 ∧
      ∃ z ∈ Fiber k h (n-1), unary u.f x = y + unary s z

/-- Only a right inverse on closed homogeneous cochains, modulo a
boundary in the actual target, is demanded of the reverse A∞ map. -/
def RightH (v : Columns h s g r) : Prop :=
  ∀ (n : ℤ) (y : Letters k B), y ∈ Fiber k h n → unary s y = 0 →
    ∃ z ∈ Fiber k h (n-1), unary u.f (unary v.f y) = y + unary s z

theorem reverse (q : u.IsoH) (v : Columns h s g r) (a : u.RightH v) : v.IsoH := by
  constructor
  · intro n y hy dy t ht et
    obtain ⟨z,hz,ez⟩ := a n y hy dy
    refine ⟨unary u.f t - z,Submodule.sub_mem _ (u.letters ht) hz,?_⟩
    rw [map_sub,u.comm,← et,ez,add_sub_cancel_right]
  · intro n x hx dx
    have c : unary s (unary u.f x) = 0 := by rw [u.comm,dx,map_zero]
    have d : unary r (unary v.f (unary u.f x) - x) = 0 := by
      rw [map_sub,v.comm,c,map_zero,dx,sub_self]
    obtain ⟨t,ht,et⟩ := a n _ (u.letters hx) c
    obtain ⟨z,hz,ez⟩ := q.detect n _ (Submodule.sub_mem _ (v.letters (u.letters hx)) hx)
      d t ht (by rw [map_sub,et,add_sub_cancel_left])
    refine ⟨unary u.f x,u.letters hx,c,z,hz,?_⟩
    rw [← ez]
    abel

theorem post_quasi (q : u.IsoH) (p : ToTarget i m g r) (n : ℤ) :
    LevelQuasi i h (u.follow p).f s n := by
  constructor
  · intro x hx
    obtain ⟨hx',dx⟩ := (p.qi n).toCycle x hx
    rw [follow_first]
    exact ⟨u.letters hx', by rw [u.comm,dx,map_zero]⟩
  · intro x hx y hy ey
    obtain ⟨hx',dx⟩ := (p.qi n).toCycle x hx
    rw [follow_first] at ey
    obtain ⟨z,hz,ez⟩ := q.detect n _ hx' dx y hy ey
    exact (p.qi n).reflect x hx z hz ez
  · intro y hy dy
    obtain ⟨x,hx,dx,z,hz,ez⟩ := q.lift n y hy dy
    obtain ⟨w,hw,t,ht,et⟩ := (p.qi n).onto x hx dx
    refine ⟨w,hw,z + unary u.f t,Submodule.add_mem _ hz (u.letters ht),?_⟩
    rw [follow_first,et,map_add,ez,map_add,u.comm,add_assoc]

def post (q : u.IsoH) (p : ToTarget i m g r) : ToTarget i m h s :=
  ⟨(u.follow p).f,(u.follow p).empty,(u.follow p).grade,(u.follow p).chain,u.post_quasi q p⟩

theorem both (q : u.IsoH) (v : Columns h s g r) (a : u.RightH v) :
    Nonempty (ToTarget i m g r) ↔ Nonempty (ToTarget i m h s) :=
  ⟨fun ⟨p⟩ => ⟨u.post q p⟩,fun ⟨p⟩ => ⟨v.post (u.reverse q v a) p⟩⟩

#print axioms reverse
#print axioms post_quasi
#print axioms post
#print axioms both
end Columns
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
namespace Via
open Characteristic Characteristic.DiagonalBar
open Characteristic.K.HExt
variable {D E : DiagonalDGA.Algebra.{0,0} k}
    (P : Presented D g r) (Q : Presented E h s)
    (F : DiagonalDGA.Morphism (RingHom.id k) D E)

/-- Read a single homogeneous piece using a temporary linear extension.
The restriction of the assembled map to every piece is proved below. -/
def read (n : ℤ) : Letters k A →ₗ[k] D.c.X n :=
  (P.frame n).toLinearMap.exists_extend.choose

theorem read_code (n : ℤ) (x : D.c.X n) :
    read P n (P.code n x) = x := by
  have e := LinearMap.congr_fun (P.frame n).toLinearMap.exists_extend.choose_spec
    ((P.frame n).symm x)
  exact e.trans ((P.frame n).apply_symm_apply _)

theorem decode (n : ℤ) {x : Letters k A} (hx : x ∈ Fiber k g (n-1)) :
    ∃ v : D.c.X n, P.code n v = x :=
  ⟨P.frame n ⟨_,hx⟩, by simp [Presented.code]⟩

theorem encode_injective (n : ℤ) : Function.Injective (P.code n) :=
  fun _ _ e => (P.frame n).symm.injective (Subtype.ext e)

def linear : Letters k A →ₗ[k] Letters k B :=
  StrictDG.assemble g (fun n =>
    (Q.code n).comp (((DiagonalBar.Frame.chainOf F).app n).comp (read P n)))

theorem at_code (n : ℤ) (x : D.c.X n) :
    linear P Q F (P.code n x) = Q.code n ((DiagonalBar.Frame.chainOf F).app n x) := by
  rw [linear,StrictDG.assemble_apply _ (fiber_iff.mp (P.weights x)),
    LinearMap.comp_apply,LinearMap.comp_apply,read_code]

theorem respects {n : ℤ} {x : Letters k A} (hx : Grade g n x) :
    Grade h n (linear P Q F x) := by
  obtain ⟨a,rfl⟩ := decode P (n+1) (x:=x) (by rw [add_sub_cancel_right];exact fiber_iff.mpr hx)
  rw [at_code]
  simpa only [add_sub_cancel_right] using
    (fiber_iff.mp (Q.weights ((DiagonalBar.Frame.chainOf F).app (n+1) a)))

theorem differential (x : Letters k A) :
    unary s (linear P Q F x) = linear P Q F (unary r x) := by
  refine P.through x (fun v => unary s (linear P Q F v) = linear P Q F (unary r v))
    (by simp) ?_ ?_ ?_
  · intro a b ha hb
    simp only [map_add,ha,hb]
  · intro c a ha
    simp only [map_smul,ha]
  · intro n a
    rw [at_code,Q.diff_code,P.diff_code,at_code,(DiagonalBar.Frame.chainOf F).comm]

theorem product (x y : Letters k A) :
    Q.strict.mul (linear P Q F x) (linear P Q F y) =
      linear P Q F (P.strict.mul x y) := by
  let f := linear P Q F
  refine P.through x (fun v => Q.strict.mul (f v) (f y) = f (P.strict.mul v y))
    (by simp) ?_ ?_ ?_
  · intro a b ha hb
    simp only [map_add,LinearMap.add_apply,ha,hb]
  · intro c a ha
    simp only [map_smul,LinearMap.smul_apply,ha]
  intro p a
  refine P.through y (fun v =>
    Q.strict.mul (f (P.code p a)) (f v) = f (P.strict.mul (P.code p a) v))
    (by simp) ?_ ?_ ?_
  · intro a b ha hb
    simp only [map_add,ha,hb]
  · intro c a ha
    simp only [map_smul,ha]
  intro q b
  change Presented.prod h s (linear P Q F (P.code p a)) (linear P Q F (P.code q b)) =
    linear P Q F (Presented.prod g r (P.code p a) (P.code q b))
  rw [at_code,at_code,P.prod_code rfl,Q.prod_code rfl,at_code,DiagonalBar.Frame.chainOf_mul]

/-- RawDG has differential minus the suspended unary row on either side. -/
def strictMap : StrictDG P.strict Q.strict where
  f := linear P Q F
  grade := respects P Q F
  chain x := by
    change (-unary s) (linear P Q F x) = linear P Q F ((-unary r) x)
    rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg,differential]
  product := product P Q F

def edge : Columns g r h s where
  f := Unary.Taylor.strict (linear P Q F)
  empty := by simp [Unary.Taylor.strict,corestrict_word]
  grade := Unary.Taylor.strict_graded _ (fun a => respects P Q F (atom_grade g a))
  chain := by
    rw [Unary.Taylor.diagonal_expand]
    apply LinearMap.ext
    intro x
    have e := (strictMap P Q F).natural x
    change insertionBar h Q.strict.m (diagonal (linear P Q F) x) =
      diagonal (linear P Q F) (insertionBar g P.strict.m x) at e
    rw [P.forms,Q.forms] at e
    exact e.symm

theorem first : unary (edge P Q F).f = linear P Q F := by
  apply HHBarMap.ext_letter
  intro a
  rw [unary_single]
  change linear P Q F (corestrict (word [a])) = _
  simp only [corestrict_word]

#print axioms read_code
#print axioms decode
#print axioms encode_injective
#print axioms at_code
#print axioms respects
#print axioms differential
#print axioms product
#print axioms strictMap
#print axioms edge
#print axioms first
end Via
end HigherReconstruction.ContactDescent.Small.Bridge
end
