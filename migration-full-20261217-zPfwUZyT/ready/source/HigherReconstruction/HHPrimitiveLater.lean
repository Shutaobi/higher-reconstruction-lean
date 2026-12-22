import HigherReconstruction.HHPrimitiveCanonical
import HigherReconstruction.HHPrimitiveComposites

/-!
# §4: every higher step, on the two retained bases

For n ≥ d and q=−n−1 two lifts exist from the Ext^{n+2} bound.
Their actual unary composites are identities by Ext^{n+1} vanishing;
no Ext rank comparison, finiteness in degree d, or matching of simple
representatives is needed in this tail.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}

namespace Cut

theorem restore_lower (g : B → ℤ) (q : ℤ) (f : Arrays k A B) :
    (expand (up k g q)).comp (zeroLift (grade g q) q (push g q f)) =
      zeroLift g q f := by
  rw [lift_push,← LinearMap.comp_assoc,up_down]
  conv => lhs; rw [← zeroLift_projects g q f,← LinearMap.comp_assoc,
      (stages_comp g q (q+1) (by omega)).2]
  exact zeroLift_projects _ _ _

theorem retract_cut (l : LowerArrow M N q) (g : LowerArrow N M q)
    (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (h : q ≤ -1)
    (inv : l.Retracts g) :
    LowerRetract (window M m h) (window N n h) (target l n h) (target g m h) := by
  change (stage M.g (q+1)).comp ((expand (up k M.g q)).comp
    ((zeroLift (grade M.g q) q (push M.g q g.f)).comp
      ((expand (up k N.g q)).comp (zeroLift (grade N.g q) q (push N.g q l.f))))) =
        stage M.g (q+1)
  rw [restore_lower,← LinearMap.comp_assoc _ _ (expand (up k M.g q)),restore_lower,inv,
    stage_idempotent]

theorem up_top_inj (M : Model k A R) (m : ∀ a, M.m [a] = 0) (h : q ≤ -1) :
    Function.Injective (topUnary q (window M m h).gr) := by
  let w := window M m h
  suffices Function.LeftInverse (topUnary q w.proj.grade) (topUnary q w.gr) from this.injective
  intro x
  apply Subtype.ext
  apply read_letter_eq
  change letter (unary w.proj.f (unary w.j (out k (model M m h).g q x))) =
    letter (out k (model M m h).g q x)
  rw [← expand_letter,← expand_letter,← LinearMap.comp_apply,w.pj,LinearMap.id_apply]

theorem bijective_remove {X Y Z : Type u} {f : X → Y} {g : Y → Z}
    (inj : Function.Injective g) (e : Function.Bijective (g ∘ f)) : Function.Bijective f := by
  refine ⟨e.injective.of_comp,fun y => ?_⟩
  obtain ⟨x,h⟩ := e.surjective (g y)
  exact ⟨x,inj h⟩

variable {Q Q' J J' : Type u} [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R}
  {P : DGSide U Q} {P' : DGSide U' Q'} (L : Resolutions P) (L' : Resolutions P')
  (t : Transition M U) (t' : Transition N U')
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U' t'.amap)))
variable (l : LowerArrow M N q) (g : LowerArrow N M q)
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  (deep : q ≤ -2) (e : l.f [] = 0) (e' : g.f [] = 0)
  (inv : l.Retracts g) (inv' : g.Retracts l)
  [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) (Top k N.g q)] [IsScalarTower k (Env k R) (Top k N.g q)]
  (aM : SourceActions M q) (aN : SourceActions N q)
  (fm : letI := leftModule k R (Top k M.g q); Module.Finite R (Top k M.g q))
  (fn : letI := leftModule k R (Top k N.g q); Module.Finite R (Top k N.g q))
variable {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))
  (eig : EigenInput k) (cutoff : ℤ) (high : cutoff < -q)
  (bound : ∀ i j, cutoff < j → Subsingleton (pairExt L i j))
  (bound' : ∀ i j, cutoff < j → Subsingleton (pairExt L' i j))

set_option maxHeartbeats 1300000 in
include qi qi' m n deep aM aN e e' inv inv' fm fn high eig bound bound' hI residue in
theorem later :
    ∃ (F : Lift l (by omega)) (G : Lift g (by omega)),
      Function.Bijective (topUnary q F.property.grade) ∧
      Function.Bijective (topUnary q G.property.grade) := by
  have h : q ≤ -1 := by omega
  let s := data l m n h deep e
  let r := data g n m h deep e'
  letI := transfer (top M m h) R
  letI := transfer_tower (R := R) (top M m h)
  letI := transfer (top N n h) R
  letI := transfer_tower (R := R) (top N n h)
  let w := window M m h
  let v := window N n h
  have aT := source M m h aM
  have aB := source N n h aN
  have aF := s.pulled (target l n h).id0 aB
  have aG := r.pulled (target g m h).id0 aT
  have ft := finite_transfer fm (w.topEquiv aM aT m (minimal M m h) deep)
  have fb := finite_transfer fn (v.topEquiv aN aB n (minimal N n h) deep)
  obtain ⟨x,hx,_,_,_⟩ := s.resolved_lift L aF I hI residue fb eig t qi cutoff (by omega) bound
  obtain ⟨y,hy,_,_,_⟩ := r.resolved_lift L' aG I hI residue ft eig t' qi' cutoff (by omega) bound'
  let F : Lift l h := ⟨x,hx⟩
  let G : Lift g h := ⟨y,hy⟩
  have hFG := StageData.composite_id w v s (target l n h).id0 F r (target g m h).id0 G
    (retract_cut l g m n h inv) aM L t qi I hI residue fm eig cutoff bound high
  have hGF := StageData.composite_id v w r (target g m h).id0 G s (target l n h).id0 F
    (retract_cut g l n m h inv') aN L' t' qi' I hI residue fn eig cutoff bound' high
  refine ⟨F,G,?_,?_⟩
  · exact bijective_remove (up_top_inj N n h) ⟨hFG.injective,hGF.surjective⟩
  · exact bijective_remove (up_top_inj M m h) ⟨hGF.injective,hFG.surjective⟩

#print axioms restore_lower
#print axioms retract_cut
#print axioms later
end Cut
end HigherReconstruction.HHPrimitive

