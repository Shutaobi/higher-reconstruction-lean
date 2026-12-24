import HigherReconstruction.PaperJoins.Sec033ActualRelativeCollapseCorestrictAndTaylor
import HigherReconstruction.HHBarElevCompose

/-! Heterogeneous all-arity composition in Remark 3.3, on the actual
Route and actual Koszul target. No identification of distinct label types
and no restriction to q-linear arrays. Fold equality detects equality
only on equal genuine homogeneous fibres. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped Classical
variable {k A B C : Type*} [Field k]
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

theorem relativeProjection_shiftAll33 (d : Bool) (x : Letters k (C×ℤ)) (p : ℤ) :
    relativeUnaryProjection33 d (shift (factor d*p) x) =
      relativeUnaryProjection33 d x := by
  change forget (relativeFrameLinear33 d (shift (factor d*p) x)) =
    forget (relativeFrameLinear33 d x)
  rw [relativeFrameLinear_period33,relativeForget_shift33]

theorem relativeShift_fibreAll33 (d : Bool) (g : C→ℤ) (p n : ℤ)
    (x : Letters k (C×ℤ)) (hx : x∈Fiber k (wt d g) n) :
    shift (factor d*p) x∈Fiber k (wt d g) (n+2*p) := by
  apply fiber_iff.mpr
  intro z hz
  change z∈(Finsupp.mapDomain (fun v:C×ℤ => (v.1,v.2+factor d*p)) x).support at hz
  obtain ⟨v,hv,e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
  subst z
  have h := fiber_iff.mp hx v hv
  have hs : step d*factor d=2 := by cases d <;> rfl
  change g v.1+step d*(v.2+factor d*p)=n+2*p
  change g v.1+step d*v.2=n at h
  rw [mul_add,←mul_assoc,hs]
  omega

theorem relativeProjection_fibreInjective33 (d : Bool) (g : C→ℤ)
    {n : ℤ} {x y : Letters k (C×ℤ)}
    (hx : x∈Fiber k (wt d g) n) (hy : y∈Fiber k (wt d g) n)
    (h : relativeUnaryProjection33 d x=relativeUnaryProjection33 d y) : x=y := by
  have e : relativeBucketEquiv33 d g n ⟨x,hx⟩ =
      relativeBucketEquiv33 d g n ⟨y,hy⟩ := Subtype.ext h
  exact congrArg Subtype.val ((relativeBucketEquiv33 d g n).injective e)

namespace Route
variable (d : Bool) (g : A→ℤ) (h : B→ℤ) (j : C→ℤ)
    {m : List (A×ℤ)→Letters k (A×ℤ)} {r : List (B×ℤ)→Letters k (B×ℤ)}
    (E : Route (wt d g) (wt d h) m r)
    (f : List (B×ℤ)→Letters k (C×ℤ))

theorem before_relative33
    (eb : RelativePeriodArray33 (factor d) E.terms)
    (fb : RelativePeriodArray33 (factor d) f)
    (fg : Graded (wt d h) (wt d j) f) (f0 : f []=0) :
    RelativePeriodArray33 (factor d) (E.before f) := by
  have eg (w : List (A×ℤ)) (a : B×ℤ) (ha : a∈(E.terms w).support) :
      wt d h a=degree (wt d g) w := by
    by_cases z : w=[]
    · rw [z,E.no_constant] at ha; simp at ha
    · exact E.graded w z a ha
  have fg' (w : List (B×ℤ)) (a : C×ℤ) (ha : a∈(f w).support) :
      wt d j a=degree (wt d h) w+0 := by
    rw [add_zero]
    by_cases z : w=[]
    · rw [z,f0] at ha; simp at ha
    · exact fg w z a ha
  have hbefore (w : List (A×ℤ)) : E.before f w = taylor f (expand E.terms (word w)) := by
    change corestrict (expand f (E.e.toLinearMap (word w))) = _
    rw [←E.expansion]
    change (corestrict.comp (expand f)) (expand E.terms (word w)) = _
    rw [corestrict_expand]
  have proj (w : List (A×ℤ)) : relativeUnaryProjection33 d (E.before f w) =
      taylor (relativeFoldArray33 d f)
        (expand (relativeFoldArray33 d E.terms) (word (w.map (relativeCollapseLabel33 d)))) := by
    rw [hbefore,relativeCollapse_taylor33 d h j 0 f fb fg',
      relativeCollapse_expand33 d g h E.terms eb eg,relativeWordCollapse_word33]
  intro l r a i p
  let w := l++(a,i)::r
  let w' := l++(a,i+factor d*p)::r
  have hn : degree (wt d g) w'=degree (wt d g) w+2*p := by
    have hs : step d*factor d=2 := by cases d <;> rfl
    have hd : wt d g (a,i+factor d*p)=wt d g (a,i)+2*p := by
      change g a+step d*(i+factor d*p)=g a+step d*i+2*p
      rw [mul_add,←mul_assoc,hs]
      ring
    dsimp only [w,w']
    rw [degree_append,degree_append]
    change degree (wt d g) l + (wt d g (a,i+factor d*p)+degree (wt d g) r) =
      degree (wt d g) l + (wt d g (a,i)+degree (wt d g) r)+2*p
    rw [hd]
    omega
  have hc : (w'.map (relativeCollapseLabel33 d))=w.map (relativeCollapseLabel33 d) := by
    dsimp only [w,w']
    simp only [List.map_append,List.map_cons]
    have e : relativeCollapseLabel33 d (a,i+factor d*p) = relativeCollapseLabel33 d (a,i) := by
      change (relativeFrameEquiv33 d (a,i+factor d*p)).1=(relativeFrameEquiv33 d (a,i)).1
      have q := relativeFrame_period33 d (a,i) p
      change relativeFrameEquiv33 d (a,i+factor d*p) =
        ((relativeFrameEquiv33 d (a,i)).1,(relativeFrameEquiv33 d (a,i)).2+p) at q
      rw [q]
    rw [e]
  change E.before f w'=shift (factor d*p) (E.before f w)
  have q := E.before_grade f fg
  have q₀ : E.before f w∈Fiber k (wt d j) (degree (wt d g) w) :=
    fiber_iff.mpr (q w (by simp [w]))
  have q₁ : E.before f w'∈Fiber k (wt d j) (degree (wt d g) w') :=
    fiber_iff.mpr (q w' (by simp [w']))
  apply relativeProjection_fibreInjective33 d j q₁
  · rw [hn]
    exact relativeShift_fibreAll33 d j p _ _ q₀
  · rw [relativeProjection_shiftAll33,proj,proj,hc]

end Route
#print axioms relativeProjection_shiftAll33
#print axioms relativeShift_fibreAll33
#print axioms relativeProjection_fibreInjective33
#print axioms Route.before_relative33
end HigherReconstruction.Characteristic.Unfold
