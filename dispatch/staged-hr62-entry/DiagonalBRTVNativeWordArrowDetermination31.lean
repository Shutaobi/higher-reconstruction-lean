import HigherReconstruction.DiagonalBRTVBoundedQuotientNativeWordTable31
import HigherReconstruction.DiagonalBRTVNativeWordPositiveGeneratorAtLayer31

/-! Determination of an actual strict dg-table arrow on finite native
words by its actual zero-word action and its actual epsilon action.
This is a uniqueness statement for given arrows, not their existence
and not an identification with a separately named original model. -/
open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh PointRecovery PointRecovery.Morita
universe u w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w} (T : Table.{u,u+1,w} k O)
variable (obj : BoundedCoh R → O)
variable (F G : (nativeWordTable31 k K).Arrow (T.full obj))

private theorem nativeWordArrow31_mul {A B C : BoundedCoh R} (p q : ℤ)
    (y : Word k K B C q) (x : Word k K A B p) :
    (F.f A C).app (p+q) (concatWord31 k K p q y x) =
      (T.full obj).m (add_comm q p) ((F.f B C).app q y) ((F.f A B).app p x) := by
  have h := F.mul (add_comm q p) y x
  change (F.f A C).app (p+q) (nativeWordTableM31 k K (add_comm q p) y x) = _ at h
  have hr : nativeWordTableM31 k K (add_comm q p) y x = concatWord31 k K p q y x := by
    rw [nativeWordTableM31_apply]
    rfl
  rw [hr] at h
  exact h

private theorem nativeWordArrow31_transport {A B : BoundedCoh R} {p q : ℤ}
    (e : p=q) (x : Word k K A B p) :
    (F.f A B).app q (concatWordTransport31 k K e x) =
      cast (congrArg (fun n : ℤ => ((T.full obj).hom A B).X n) e) ((F.f A B).app p x) := by
  cases e
  rfl

private theorem nativeWordArrow31_concat_agree {A B C : BoundedCoh R} (p q : ℤ)
    (y : Word k K B C q) (x : Word k K A B p)
    (hy : (F.f B C).app q y = (G.f B C).app q y)
    (hx : (F.f A B).app p x = (G.f A B).app p x) :
    (F.f A C).app (p+q) (concatWord31 k K p q y x) =
      (G.f A C).app (p+q) (concatWord31 k K p q y x) := by
  rw [nativeWordArrow31_mul k K T obj F,nativeWordArrow31_mul k K T obj G,hy,hx]

theorem nativeWordArrow31_eq_on_generators
    (hz : ∀ (A B : BoundedCoh R) (q : ℤ) (g : Homogeneous A B q),
      (F.f A B).app q (zeroWord k K g) = (G.f A B).app q (zeroWord k K g))
    (hε : ∀ (X : BoundedCoh R) (hX : K X),
      (F.f X X).app (-1) (epsilonWord31 k K X hX) =
        (G.f X X).app (-1) (epsilonWord31 k K X hX)) :
    ∀ (A B : BoundedCoh R) (q : ℤ), (F.f A B).app q = (G.f A B).app q := by
  classical
  have hw : ∀ (n : ℕ) (A B : BoundedCoh R) (q : ℤ) (x : block k K A n B q),
      (F.f A B).app q (wordIn k K n q x) = (G.f A B).app q (wordIn k K n q x) := by
    intro n
    induction n with
    | zero =>
      intro A B q x
      cases x with
      | up g => exact hz A B q g
    | succ n ih =>
      intro A B q x
      let L := ((F.f A B).app q).comp (wordIn k K (A:=A) (B:=B) (n+1) q)
      let M := ((G.f A B).app q).comp (wordIn k K (A:=A) (B:=B) (n+1) q)
      have hLM : L=M := by
        apply DirectSum.linearMap_ext (R:=k)
          (M:=fun i : OneIdx K => (ULift (Homogeneous i.1.val B (q+1-i.2)) : Type (u+1)) ⊗[k]
            (block k K A n i.1.val i.2 : Type (u+1)))
        intro i
        apply TensorProduct.ext'
        intro a v
        cases a with
        | up g =>
          change (F.f A B).app q (wordIn k K (n+1) q (layerIn k K n q i (ULift.up g ⊗ₜ[k] v))) =
            (G.f A B).app q (wordIn k K (n+1) q (layerIn k K n q i (ULift.up g ⊗ₜ[k] v)))
          rw [← nativeWordPositiveGenerator31_at_layer k K n q i g v,
            nativeWordArrow31_transport k K T obj F,nativeWordArrow31_transport k K T obj G]
          apply congrArg
          apply nativeWordArrow31_concat_agree k K T obj F G
          · exact hz i.1.val B (q+1-i.2) g
          · apply nativeWordArrow31_concat_agree k K T obj F G
            · exact hε i.1.val i.1.property
            · exact ih A i.1.val i.2 v
      exact LinearMap.congr_fun hLM x
  intro A B q
  apply DirectSum.linearMap_ext (R:=k) (M:=fun n => (block k K A n B q : Type (u+1)))
  intro n
  apply LinearMap.ext
  intro x
  exact hw n A B q x

#print axioms nativeWordArrow31_eq_on_generators
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
