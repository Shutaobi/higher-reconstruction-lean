import HigherReconstruction.DiagonalOrthogonal

/-! # Finite sums preserve left orthogonality by actual sections and projections -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}

open scoped Classical
variable {I : Type} (B : I → ModuleR Q)

def singleMap (i : I) : Natural (B i) (many B) where
  atObj X := {
    app n := LinearMap.single Λ (fun j => ((B j).c X).X n) i
    comm n x := by
      funext j
      change ((B j).c X).d n ((LinearMap.single Λ (fun l => ((B l).c X).X n) i x) j) =
        (LinearMap.single Λ (fun l => ((B l).c X).X (n+1)) i (((B i).c X).d n x)) j
      rw [LinearMap.single_apply,LinearMap.single_apply]
      by_cases h : j=i
      · subst j
        rw [Pi.single_eq_same,Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero] }
  natural {X Z} n q t e g x := by
    funext j
    change (LinearMap.single Λ (fun l => ((B l).c X).X t) i ((B i).act n q t e g x)) j =
      (B j).act n q t e g ((LinearMap.single Λ (fun l => ((B l).c Z).X n) i x) j)
    rw [LinearMap.single_apply,LinearMap.single_apply]
    by_cases h : j=i
    · subst j
      rw [Pi.single_eq_same,Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

def projectionMap (i : I) : Natural (many B) (B i) where
  atObj _ := {app _ := LinearMap.proj i,comm _ _ := rfl}
  natural _ _ _ _ _ _ := rfl

def evaluateGraded (M N : ModuleR Q) (X : Q.Obj) (e : n+q=t) (x : (M.c X).X q) :
    (maps M N).X n →ₗ[Λ] (N.c X).X t where
  toFun z := z.val X q t ⟨e⟩ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype I]

theorem many_split (z : (maps (many B) J).X n) :
    ∑ i, (before (projectionMap B i) J).app n ((before (singleMap B i) J).app n z) = z := by
  apply graded_ext
  intro X q t e x
  change evaluateGraded (many B) J X e x (∑ i, _) = _
  rw [map_sum]
  calc
    _ = ∑ i, z.val X q t ⟨e⟩
        (Pi.single (M:=fun l => ((B l).c X).X q) i (x i)) := rfl
    _ = z.val X q t ⟨e⟩ x := by
      have h : (∑ i, (show ((many B).c X).X q from
        Pi.single (M:=fun l => ((B l).c X).X q) i (x i))) = x :=
        Finset.univ_sum_single (M:=fun l => ((B l).c X).X q) x
      exact (map_sum (z.val X q t ⟨e⟩) _ _).symm.trans (congrArg (z.val X q t ⟨e⟩) h)

theorem Orthogonal.many (h : ∀ i, Orthogonal Y (B i)) : Orthogonal Y (DiagonalRight.many B) := by
  intro J hj n z hz
  choose a ha using fun i =>
    h i J hj n ((before (singleMap B i) J).app (n+1) z)
      (by rw [(before _ _).comm,hz,map_zero])
  refine ⟨∑ i, (before (projectionMap B i) J).app n (a i),?_⟩
  rw [map_sum]
  simp only [Chain.comm,ha]
  exact many_split B z

#print axioms many_split
#print axioms Orthogonal.many
end
end HigherReconstruction.DiagonalEnriched
