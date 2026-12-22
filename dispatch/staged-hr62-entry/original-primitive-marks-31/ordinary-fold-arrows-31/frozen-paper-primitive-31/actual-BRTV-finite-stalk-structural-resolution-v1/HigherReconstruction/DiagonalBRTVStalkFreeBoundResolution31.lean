import HigherReconstruction.FCBound
import HigherReconstruction.DiagonalBRTVNativeStalkSESConeProjection31
import HigherReconstruction.DiagonalBRTVNativeDerivedConeHomotopySquare31
import HigherReconstruction.DiagonalTransportTower

/-! Real bounded projective augmentations from the existing finite free
syzygy bound. The inductive cone is over the actual kernel inclusion.
We use only a strict homotopy square with zero homotopy and a genuine
short exact augmentation, not any assumed closure of perfect objects. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain Quasi)
open SYStalk.StalkBounded
open FiniteQuotient.Recognition.Periodic (Bound bound_step cover)
universe u
variable {S : Type u} [CommRing S]
set_option maxRecDepth 4300

theorem actualStalkProjectiveTerms31 (M : Coh S) [Module.Projective S M.M] :
    NativeBoundedProjective31 (object M) := by
  intro i
  by_cases h : i = 0
  · subst i
    exact inferInstanceAs (Module.Projective S M.M)
  · letI : Subsingleton ((object M).cochain.X i) :=
      SYStalk.StalkComplex.nonzero_degree_trivial M i h
    refine Module.projective_def'.mpr ⟨0,?_⟩
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _

private theorem actualNativeStalkResolutionId_quasi31 (A : BoundedCoh S) :
    (quasiIso S) (𝟙 A) := by
  change Quasi (Chain.id A.cochain)
  constructor
  · intro n y hy
    refine ⟨y,hy,0,?_⟩
    change y + A.cochain.d n 0 = y
    rw [map_zero,add_zero]
  · intro _ _ _ h
    exact h

/-- Resolve the actual ordinary stalk using concrete cones, one
finite free cover at a time. The augmentation is a chain map and
a real quasi-isomorphism in the original bounded category. -/
theorem actualStalkResolution_of_freeBound31 [IsNoetherianRing S]
    (n : ℕ) (M : Coh S) (h : Bound S n M.M) :
    ∃ Q : BoundedCoh S, NativeBoundedProjective31 Q ∧
      ∃ f : Q ⟶ object M, (quasiIso S) f := by
  induction n generalizing M with
  | zero =>
    letI : Module.Free S M.M := h
    exact ⟨object M, actualStalkProjectiveTerms31 M, 𝟙 _,
      actualNativeStalkResolutionId_quasi31 _⟩
  | succ n ih =>
    obtain ⟨m,p,hp⟩ := Module.Finite.exists_fin' S M.M
    let E : Coh S := {M := Fin m → S}
    let K : Coh S := {M := LinearMap.ker p}
    let i : K.M →ₗ[S] E.M := (LinearMap.ker p).subtype
    have hK : Bound S n K.M := bound_step h (cover p hp)
    obtain ⟨Q,hQ,g,hg⟩ := ih K hK
    have hp₀ (x : K.M) : p (i x) = 0 := x.property
    let j : object K ⟶ object E := SYStalk.StalkComplex.morphism (M:=K) (N:=E) i
    let f : Q ⟶ object E := g ≫ j
    let u : ∀ t, Q.cochain.X (t+1) →ₗ[S] (object E).cochain.X t := fun _ => 0
    have hu (t : ℤ) (x : Q.cochain.X (t+1)) :
        (𝟙 (object E) : object E ⟶ object E).app (t+1) (f.app (t+1) x) -
            j.app (t+1) (g.app (t+1) x) =
          (object E).cochain.d t (u t x) + u (t+1) (Q.cochain.d (t+1) x) := by
      change j.app (t+1) (g.app (t+1) x) - j.app (t+1) (g.app (t+1) x) =
        (object E).cochain.d t ((0 : Q.cochain.X (t+1) →ₗ[S] (object E).cochain.X t) x) +
          (0 : Q.cochain.X (t+1+1) →ₗ[S] (object E).cochain.X (t+1)) (Q.cochain.d (t+1) x)
      simp only [sub_self,LinearMap.zero_apply,map_zero,add_zero]
    let v := nativeChainConeSquare31 f j g (𝟙 (object E)) u hu
    have hv : (quasiIso S) v :=
      nativeChainConeSquare_quasi31 f j g (𝟙 (object E)) u hu hg
        (actualNativeStalkResolutionId_quasi31 (object E))
    let w : chainCone31 j ⟶ object M :=
      ordinaryStalkConeProjection31 (A:=K) (B:=E) (C:=M) i p hp₀
    have hw : (quasiIso S) w :=
      ordinaryStalkConeProjection_quasi31 (A:=K) (B:=E) (C:=M) i p hp₀
        Subtype.val_injective hp (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
    have hE : NativeBoundedProjective31 (object E) :=
      actualStalkProjectiveTerms31 E
    have hcone : NativeBoundedProjective31 (chainCone31 f) := by
      intro t
      letI : Module.Projective S ((object E).cochain.X t) := hE t
      letI : Module.Projective S (Q.cochain.X (t+1)) := hQ (t+1)
      change Module.Projective S ((object E).cochain.X t × Q.cochain.X (t+1))
      infer_instance
    exact ⟨chainCone31 f,hcone,v ≫ w,Quasi.comp hw hv⟩

#print axioms actualStalkProjectiveTerms31
#print axioms actualStalkResolution_of_freeBound31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
