import HigherReconstruction.PaperJoins.Sec052OriginalNativeGammaCoefficient
import HigherReconstruction.PaperJoins.Sec051OriginalIntrinsicGammaPhiNativeRealization
import HigherReconstruction.PaperJoins.Sec053LiteralH0EveryWordAndUnreducedDual
import HigherReconstruction.PeifferOrbitLocal

/-! Exact semantic inner squares for the native H¹ full-dual reading
of Lemma 5.2. All words are tested on the actual local-cohomology
argument. The chart marks are literal quotient maps, not HH identifications. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Parameter
open FixedPhi.Ordinary
universe u
variable {k R S A B A' B' : Type u} [Field k]
  [Ring R] [Ring S] [Algebra k R] [Algebra k S]
  [Algebra (O k) R] [Algebra (O k) S]
  [IsScalarTower k (O k) R] [IsScalarTower k (O k) S]
  [Ring A] [Ring B] [Ring A'] [Ring B']
  [Algebra k A] [Algebra k B] [Algebra k A'] [Algebra k B']
  [IsLocalRing (O k)]
  (F : Parameter k A R) (G : Parameter k B S)
  (P : Parameter k A' R) (Q : Parameter k B' S)
  (a : A ≃ₐ[k] A') (b : B ≃ₐ[k] B') (φ : A' ≃ₐ[k] B')

/-- Equality of genuine quotient-localization maps, before taking duals.
Different bases and parameter-chart representatives do not enter. -/
theorem nativeMarkedLocSame52
    (ha : ∀ x, P.q (a x) = F.q x) (hb : ∀ y, Q.q (b y) = G.q y)
    (z : Principal k R) :
    (F.intrinsic G ((a.trans φ).trans b.symm)).loc z =
      (P.intrinsic Q φ).loc z := by
  let θ := (a.trans φ).trans b.symm
  have eqbar : F.bar G θ = P.bar Q φ := by
    ext d
    obtain ⟨x,rfl⟩ := F.onto d
    rw [F.bar_q, ← ha x, P.bar_q, ← hb (θ x)]
    exact congrArg Q.q (b.apply_symm_apply (φ (a x)))
  obtain ⟨n,x,rfl⟩ := slot_rep z
  let e := Step.chosen P.basis (P.bar Q φ)
  calc
    _ = e.push F.basis (slot (k:=k) n x) :=
      F.intrinsic_step G θ eqbar e _
    _ = e.push P.basis (slot (k:=k) n x) :=
      (e.push_slot F.basis n x).trans (e.push_slot P.basis n x).symm
    _ = _ := (P.intrinsic_step Q φ rfl e _).symm

section FullDual
variable {X Y : Type u} [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y]
variable (ra : X ≃ₗ[k] Principal k R) (rb : Y ≃ₗ[k] Principal k S)

/-- Pullback of full algebraic functionals on the native local-cohomology
carrier. The argument is an actual H¹ class, not a functional-space label. -/
def nativePrincipalDualRead52 :
    Omega k R ≃ₗ[k] (X →ₗ[k] k) :=
  Omega.unwrap.trans (ra.symm.arrowCongr (LinearEquiv.refl k k))

/- With the physical local-cohomology read maps, this is exactly the
cochain pullback by the same given algebra φ and the inverse of its
localization map. It is a pointwise statement, not an abstract
isomorphism-of-image-sets theorem. -/
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem nativePrincipalPhiWord52
    (f : List A' → (X →ₗ[k] k)) (w : List B') (z : Y) :
    let ja := nativePrincipalDualRead52 ra
    let jb := nativePrincipalDualRead52 rb
    let loc := (ra.trans (P.intrinsic Q φ).loc).trans rb.symm
    jb (push (P.intrinsic Q φ).change (fun xs => ja.symm (f xs)) w) z =
      f (w.map φ.symm) (loc.symm z) := by
  intro ja jb loc
  let u := ja.symm (f (w.map φ.symm))
  have h := P.phiSharp Q φ (fun xs => ja.symm (f xs)) w (rb z)
  calc
    _ = Omega.unwrap u ((P.intrinsic Q φ).loc.symm (rb z)) := h
    _ = ja u (loc.symm z) := by
      change Omega.unwrap u ((P.intrinsic Q φ).loc.symm (rb z)) =
        Omega.unwrap u (ra (ra.symm ((P.intrinsic Q φ).loc.symm (rb z))))
      rw [ra.apply_symm_apply]
    _ = _ := congrArg (fun q : X →ₗ[k] k => q (loc.symm z)) (ja.apply_symm_apply _)

/- Same word formula for the earlier geometric odd read, once its
   pointwise physical mark has been identified. No claim of naturality
   for an arbitrary AA' or BB' vector-space equivalence. -/
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem nativeMarkedGammaWord52
    (ja : Omega k R ≃ₗ[k] (X →ₗ[k] k))
    (jb : Omega k S ≃ₗ[k] (Y →ₗ[k] k))
    (ha : ∀ x z, ja x z = Omega.unwrap x (ra z))
    (hb : ∀ x z, jb x z = Omega.unwrap x (rb z))
    (f : List A' → (X →ₗ[k] k)) (w : List B') (z : Y) :
    let loc := (ra.trans (P.intrinsic Q φ).loc).trans rb.symm
    jb (push (P.intrinsic Q φ).change (fun xs => ja.symm (f xs)) w) z =
      f (w.map φ.symm) (loc.symm z) := by
  intro loc
  let u := ja.symm (f (w.map φ.symm))
  calc
    _ = Omega.unwrap (push (P.intrinsic Q φ).change (fun xs => ja.symm (f xs)) w) (rb z) :=
      hb _ _
    _ = Omega.unwrap u ((P.intrinsic Q φ).loc.symm (rb z)) :=
      P.phiSharp Q φ (fun xs => ja.symm (f xs)) w (rb z)
    _ = ja u (loc.symm z) := by
      have h := (ha u (loc.symm z)).symm
      change Omega.unwrap u (ra (ra.symm ((P.intrinsic Q φ).loc.symm (rb z)))) = _ at h
      rw [ra.apply_symm_apply] at h
      exact h
    _ = _ := congrArg (fun q : X →ₗ[k] k => q (loc.symm z)) (ja.apply_symm_apply _)

end FullDual
#print axioms nativeMarkedGammaWord52
#print axioms nativeMarkedLocSame52
#print axioms nativePrincipalPhiWord52
end HigherReconstruction.ResidueDual.Parameter
end
