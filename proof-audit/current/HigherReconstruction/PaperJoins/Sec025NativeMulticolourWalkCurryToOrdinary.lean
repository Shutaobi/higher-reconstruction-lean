import HigherReconstruction.PaperJoins.Sec025RealMulticolourOrdinaryProductTotalToWalk

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.AmbientOrdinary25
open DiagonalTower DiagonalEnriched DiagonalWeights
open HigherReconstruction.PointRecovery.Morita.Table

universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d j : S} {p r n : ℤ}

/-- At an empty layout the scalar 1 really reads the map from the tensor unit. -/
def emptyFromUnit25 (V : ModuleCat.{v} k) (b : V) : k →ₗ[k] V where
  toFun a := a • b
  map_add' a c := add_smul a c b
  map_smul' a c := mul_smul a c b

theorem emptyFromUnit_read25 (V : ModuleCat.{v} k) (b : V) : emptyFromUnit25 V b 1 = b :=
  one_smul k b

theorem emptyFromUnit_unique25 (V : ModuleCat.{v} k) (f : k →ₗ[k] V) :
    emptyFromUnit25 V (f 1) = f := by
  apply LinearMap.ext
  intro a
  change a • f 1 = f a
  calc a • f 1 = f (a • (1:k)) := (f.map_smul a 1).symm
       _ = f a := by rw [smul_eq_mul,mul_one]

/-- Filling a specified original layout; source, target and each degree are fixed. -/
private def Args (L : Table.{u,v,w} k S) {x : S} : {y : S} → Layout S x y → Type v
  | _, .nil => PUnit
  | _, @Layout.cons _ _ y z p l => (L.hom y z).X p × Args L l

private def filled : {y : S} → (l : Layout S x y) → Args L l → Walk L x y
  | _, .nil, _ => .nil x
  | _, .cons _ _ l, t => .cons t.1 (filled l t.2)

private def slotsOf : {y : S} → (v : Walk L x y) → Args L (layout v)
  | _, .nil _ => PUnit.unit
  | _, .cons a v => (a,slotsOf v)

private theorem filled_slots (v : Walk L x y) : filled (layout v) (slotsOf v) = v := by
  induction v with
  | nil => rfl
  | cons a t ih => exact congrArg (fun v => Walk.cons a v) ih

private theorem layout_filled (l : Layout S x y) :
    ∀ t : Args L l, layout (filled l t) = l := by
  induction l with
  | nil => intro t; rfl
  | @cons d y p l ih =>
    rintro ⟨a,t⟩
    exact congrArg (fun l' => Layout.cons y p l') (ih t)

/-- Evaluation on any pure tuple of the given layout. -/
private def readAt (V : ModuleCat.{v} k) :
    {y : S} → (l : Layout S x y) → Args L l → Cur L l V →ₗ[k] V
  | _, .nil, _ => LinearMap.id
  | _, @Layout.cons _ _ y z p l, t =>
    (readAt V l t.2).comp (evalAt (V:=ModuleCat.of k ((L.hom y z).X p)) t.1)

private theorem readAt_ext (V : ModuleCat.{v} k) (l : Layout S x y) :
    ∀ a b : Cur L l V, (∀ t : Args L l, readAt V l t a = readAt V l t b) → a=b := by
  induction l with
  | nil => intro a b h; exact h PUnit.unit
  | @cons d y p l ih =>
    intro a b h
    change (show (L.hom d y).X p →ₗ[k] Cur L l V from a) = b
    apply LinearMap.ext
    intro c
    exact ih _ _ (fun t => h (c,t))

private theorem readAt_slots (V : ModuleCat.{v} k) (v : Walk L x y) :
    ∀ a : Cur L (layout v) V, ev V v a = readAt V (layout v) (slotsOf v) a := by
  induction v with
  | nil => intro a; rfl
  | @cons d y p c t ih =>
    intro a
    exact ih ((show (L.hom d y).X p →ₗ[k] Cur L (layout t) V from a) c)

private theorem readAt_family (V : ModuleCat.{v} k) (l : Layout S x y) :
    ∀ (t : Args L l) (F : ∀ l' : Layout S x y, Cur L l' V),
      ev V (filled l t) (F (layout (filled l t))) = readAt V l t (F l) := by
  induction l with
  | nil => intro t F; rfl
  | @cons d y p l ih =>
    rintro ⟨a,t⟩ F
    let g (l' : Layout S x d) : Cur L l' V :=
      (show (L.hom d y).X p →ₗ[k] Cur L l' V from F (.cons y p l')) a
    exact ih t g

private theorem snoc_filled (v : Walk L z j) (a : (L.hom y z).X p) (t : Walk L x y) :
    (v.append (.cons a (.nil y))).append t = v.append (.cons a t) := by
  induction v with
  | nil => rfl
  | cons b v ih => exact congrArg (fun w => Walk.cons b w) ih

private def valueAt (f : Walk.TermsAt L r) (n : ℤ) (v : Walk L x y) : (L.hom x y).X n :=
  if h : v.deg+r=n then f v h else 0

private theorem slotAt (f : Walk.TermsAt L r) (hf : Walk.Multilinear f)
    (v : Walk L y z) (t : Walk L x d) (p n : ℤ) :
    ∃ e : (L.hom d y).X p →ₗ[k] (L.hom x z).X n,
      ∀ a, valueAt f n (v.append (.cons a t)) = e a := by
  by_cases h : v.deg+(p-1+t.deg)+r=n
  · obtain ⟨e,he⟩ := hf (p:=p) v t h
    refine ⟨e,fun a => ?_⟩
    rw [valueAt,dif_pos (show (v.append (.cons a t)).deg+r=n by
      rw [Walk.deg_append,Walk.deg_cons]; exact h)]
    exact he a
  · refine ⟨0,fun a => ?_⟩
    change (if h' : (v.append (.cons a t)).deg+r=n then f _ h' else 0) = 0
    exact dif_neg (show ¬(v.append (.cons a t)).deg+r=n by
      rw [Walk.deg_append,Walk.deg_cons]; exact h)

/-- Build each curried row with its actual original prefix still attached.
Linearity in the head is tested on every tail, then supplied by exactly that Slot. -/
private theorem curryRow (f : Walk.TermsAt L r) (hf : Walk.Multilinear f) (l : Layout S x y) :
    ∀ {z : S} (v : Walk L y z) (n : ℤ),
      ∃ c : Cur L l (ModuleCat.of k ((L.hom x z).X n)), ∀ t : Args L l,
        readAt (ModuleCat.of k ((L.hom x z).X n)) l t c =
          valueAt f n (v.append (filled l t)) := by
  induction l with
  | nil =>
    intro z v n
    exact ⟨valueAt f n (v.append (.nil x)),fun _ => rfl⟩
  | @cons d y p l ih =>
    intro z v n
    let V := ModuleCat.of k ((L.hom x z).X n)
    let g (a : (L.hom d y).X p) : Cur L l V :=
      (ih (v.append (.cons a (.nil d))) n).choose
    have hg (a : (L.hom d y).X p) (t : Args L l) :
        readAt V l t (g a) = valueAt f n (v.append (.cons a (filled l t))) :=
      ((ih (v.append (.cons a (.nil d))) n).choose_spec t).trans
        (congrArg (valueAt f n) (snoc_filled v a (filled l t)))
    let E : (L.hom d y).X p →ₗ[k] Cur L l V := {
      toFun := g
      map_add' := by
        intro a b
        apply readAt_ext V l
        intro t
        obtain ⟨m,hm⟩ := slotAt f hf v (filled l t) p n
        simp only [map_add,hg,hm]
      map_smul' := by
        intro c a
        change g (c • a) = c • g a
        apply readAt_ext V l
        intro t
        obtain ⟨m,hm⟩ := slotAt f hf v (filled l t) p n
        simp only [map_smul,hg,hm] }
    exact ⟨E,fun t => hg t.1 t.2⟩

def productOfTerms25 (f : Walk.TermsAt L r) (hf : Walk.Multilinear f) : Product L r :=
  fun _ y l n _ => (curryRow f hf l (.nil y) n).choose

theorem productOfTerms_read25 (f : Walk.TermsAt L r) (hf : Walk.Multilinear f)
    (v : Walk L x y) (h : v.deg+r=n) :
    terms (productOfTerms25 f hf) v h = f v h := by
  let V := ModuleCat.of k ((L.hom x y).X n)
  calc
    terms (productOfTerms25 f hf) v h = ev V v ((curryRow f hf (layout v) (.nil y) n).choose) :=
      on_component (productOfTerms25 f hf) v h
    _ = readAt V (layout v) (slotsOf v) _ := readAt_slots V v _
    _ = valueAt f n ((Walk.nil y).append (filled (layout v) (slotsOf v))) :=
      (curryRow f hf (layout v) (.nil y) n).choose_spec _
    _ = f v h := by rw [Walk.append_nil,filled_slots,valueAt,dif_pos h]

private theorem sameTerms {P Q : Product L r}
    (e : ∀ {x y : S} {n : ℤ} (v : Walk L x y) (h : v.deg+r=n),
      terms P v h = terms Q v h) : P=Q := by
  funext x y l n h
  let V := ModuleCat.of k ((L.hom x y).X n)
  apply readAt_ext V l
  intro t
  have hw : (filled l t).deg+r=n := by
    rw [walk_wt]
    change (layout (filled l t)).grades.sum-ar (layout (filled l t)).grades+r=n
    rw [layout_filled]
    exact h
  have readP (C : Product L r) :
      terms C (filled l t) hw = readAt V l t (C x y l n h) := by
    let G (s : Layout S x y) : Cur L s V :=
      if j : s.grades.sum-ar s.grades+r=n then C x y s n j else 0
    calc
      terms C (filled l t) hw = ev V (filled l t) (G _) := rfl
      _ = readAt V l t (G l) := readAt_family V l t G
      _ = _ := by simp only [G,dif_pos h]
  exact (readP P).symm.trans ((e _ hw).trans (readP Q))

/-- The two actual encodings are inverse, without choosing bases or bounding arity. -/
def originalLayoutTermsEquiv25 (L : Table.{u,v,w} k S) (r : ℤ) :
    Product L r ≃ { f : Walk.TermsAt L r // Walk.Multilinear f } where
  toFun P := ⟨terms P,terms_linear P⟩
  invFun F := productOfTerms25 F.val F.property
  left_inv P := sameTerms (fun v h => productOfTerms_read25 (terms P) (terms_linear P) v h)
  right_inv F := by
    apply Subtype.ext
    funext x y n v h
    exact productOfTerms_read25 F.val F.property v h

/-- Undo the actual suspension involution before currying a signed native family. -/
def signedProductOfTerms25 (f : Walk.TermsAt L r) (hf : Walk.Multilinear f) : Product L r :=
  productOfTerms25 (translate f) (translate_linear hf)

theorem signedProduct_reads25 (f : Walk.TermsAt L r) (hf : Walk.Multilinear f) :
    Eq (α:=Walk.TermsAt L r) (translate (terms (signedProductOfTerms25 f hf))) f := by
  funext x y n v h
  change twist (signExp r (degrees v))
    (terms (productOfTerms25 (translate f) (translate_linear hf)) v h) = f v h
  rw [productOfTerms_read25]
  change twist (signExp r (degrees v)) (twist (signExp r (degrees v)) (f v h)) = f v h
  by_cases h' : signExp r (degrees v)%2=0 <;> simp [twist,h']

theorem signedProduct_differential25 (f : Walk.TermsAt L r) (hf : Walk.Multilinear f)
    (v : Walk L x y) (h : v.deg+r=n) :
    twist (signExp (r+1) (degrees v))
      (ordinaryDifferential (terms (signedProductOfTerms25 f hf)) v h) =
        (L.hom x y).d n (f v h)-Walk.rhs f v (congrArg (·+1) h) := by
  exact (ordinaryDifferential_to_actual_rhs (terms (signedProductOfTerms25 f hf)) v h).trans
    (congrArg (fun t : Walk.TermsAt L r =>
      (L.hom x y).d n (t v h)-Walk.rhs t v (congrArg (·+1) h)) (signedProduct_reads25 f hf))

private theorem signMono {A : Type*} [AddCommGroup A] (i : ℤ) :
    Function.Injective (fun v : A => twist i v) := by
  intro a b h
  by_cases e : i%2=0 <;> simpa [twist,e] using h

theorem signedProduct_closed_iff25 (f : Walk.TermsAt L r) (hf : Walk.Multilinear f) :
    OrdinaryClosed (signedProductOfTerms25 f hf) ↔ Walk.Closed f := by
  constructor
  · intro hc x y n v h
    apply sub_eq_zero.mp
    calc
      _ = twist (signExp (r+1) (degrees v))
        (ordinaryDifferential (terms (signedProductOfTerms25 f hf)) v h) :=
          (signedProduct_differential25 f hf v h).symm
      _ = 0 := by rw [hc v h]; simp [twist]
  · intro hc x y n v h
    apply signMono (signExp (r+1) (degrees v))
    exact (signedProduct_differential25 f hf v h).trans
      ((sub_eq_zero.mpr (hc v h)).trans (by simp [twist]))

private theorem cycle_eq_terms {c e : Walk.Cycle L r}
    (h : Eq (α:=Walk.TermsAt L r) c.terms e.terms) : c=e := by
  let A := {f : Walk.TermsAt L r // Walk.Multilinear f ∧ Walk.Closed f}
  let a : A := ⟨c.terms,c.linear,c.cycle⟩
  let b : A := ⟨e.terms,e.linear,e.cycle⟩
  let build (f : A) : Walk.Cycle L r := ⟨f.val,f.property.1,f.property.2⟩
  have same : a = b := Subtype.ext h
  exact congrArg build same

/-- In particular every native representative on an actual many-object graph
comes from the SAME ordinary cochain, at every arity and every object. -/
theorem actualCycle_from_ordinary25 (c : Walk.Cycle L r) :
    ∃ (P : Product L r) (hP : OrdinaryClosed P), ordinaryToWalkCycle P hP = c := by
  refine ⟨signedProductOfTerms25 c.terms c.linear,
    (signedProduct_closed_iff25 c.terms c.linear).mpr c.cycle,?_⟩
  exact cycle_eq_terms (signedProduct_reads25 c.terms c.linear)

/-- Native homotopy iff an ordinary product-total primitive, including its
objectwise empty coefficient. The backward direction is the original 341 lemma. -/
theorem actualCohomologous_iff_ordinaryPrimitive25 (P Q : Product L 0)
    (hP : OrdinaryClosed P) (hQ : OrdinaryClosed Q) :
    Walk.Cohomologous (ordinaryToWalkCycle P hP) (ordinaryToWalkCycle Q hQ) ↔
      ∃ U : Product L (-1), ∀ {x y : S} {n : ℤ} (v : Walk L x y) (h : v.deg+(-1)=n),
        terms P v (n:=n+1) (by omega) - terms Q v (n:=n+1) (by omega) =
          ordinaryDifferential (terms U) v h := by
  constructor
  · intro hom
    obtain ⟨g,hg,he⟩ := hom
    refine ⟨signedProductOfTerms25 g hg,?_⟩
    intro x y n v h
    apply signMono (signExp 0 (degrees v))
    have sub (a b : (L.hom x y).X (n+1)) :
        twist (signExp 0 (degrees v)) (a-b) =
          twist (signExp 0 (degrees v)) a-twist (signExp 0 (degrees v)) b := by
      unfold twist
      split <;> abel
    exact (sub _ _).trans ((he v h).trans (signedProduct_differential25 g hg v h).symm)
  · rintro ⟨U,dU⟩
    exact ordinaryPrimitive_to_actualCohomologous P Q U hP hQ dU

#print axioms emptyFromUnit_unique25
#print axioms originalLayoutTermsEquiv25
#print axioms signedProduct_differential25
#print axioms actualCycle_from_ordinary25
#print axioms actualCohomologous_iff_ordinaryPrimitive25
end HigherReconstruction.PointRecovery.Morita.Table.Walk.AmbientOrdinary25
end
