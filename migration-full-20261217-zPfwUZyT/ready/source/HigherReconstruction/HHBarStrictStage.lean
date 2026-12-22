import HigherReconstruction.HHBarStrictFactor

/-!
# §4: restricting a stage map with no given lift

F is a map between two actual dg stages. No map Q→Q' is assumed.
For each b above both cutoffs its induced map on the common stage
is forced, graded, multiplicative, and commutes with the differential.
The formula still makes sense when b is above only the target cutoff.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}



variable {A' A'' R' R'' Q' Q'' : Type u} [Ring R'] [Algebra k R'] [Ring R''] [Algebra k R'']
  [Ring Q'] [Algebra k Q'] [Ring Q''] [Algebra k Q'']
  {M' : Model k A' R'} {P' : DGSide M' Q'} {M'' : Model k A'' R''} {P'' : DGSide M'' Q''}
  {c b : ℤ}


namespace StrictDG
variable {c' c'' a : ℤ}
  (F : StrictDG (P.truncW c) (P.truncD c) (P'.truncW c') (P'.truncD c'))
  (G : StrictDG (P'.truncW c') (P'.truncD c') (P''.truncW c'') (P''.truncD c''))
  (h : c ≤ b) (h' : c' ≤ b) (h'' : c'' ≤ b)


noncomputable def restrictStage :
    StrictDG (P.truncW b) (P.truncD b) (P'.truncW b) (P'.truncD b) :=
  (((P.cutArrow c).thenMap F).thenMap (P'.stepArrow h')).factor
    (fun _ hi => P'.trunc_below b hi)

theorem restrictStage_mk (x : Q) :
    (F.restrictStage h').alg (P.projCut b x) = P'.cutMap h' (F.alg (P.projCut c x)) := rfl

theorem restrictStage_square :
    (P.stepArrow h).thenMap (F.restrictStage h') = F.thenMap (P'.stepArrow h') := by
  apply StrictDG.ext
  intro y
  obtain ⟨x,rfl⟩ := P.projCut_surj c y
  change (F.restrictStage h').alg (P.cutMap h (P.projCut c x)) =
    P'.cutMap h' (F.alg (P.projCut c x))
  rw [cutMap_mk,restrictStage_mk]

theorem restrictStage_unique (J : StrictDG (P.truncW b) (P.truncD b)
    (P'.truncW b) (P'.truncD b))
    (sq : (P.stepArrow h).thenMap J = F.thenMap (P'.stepArrow h')) : J = F.restrictStage h' := by
  apply StrictDG.ext
  intro y
  obtain ⟨x,rfl⟩ := P.cutMap_surj h y
  rw [← F.restrictStage_square h h'] at sq
  exact congrArg (fun f => f.alg x) sq

theorem restrictStage_ident (P : DGSide M Q) :
    (ident (P.truncW c) (P.truncD c)).restrictStage h = ident (P.truncW b) (P.truncD b) := by
  apply StrictDG.ext
  intro y
  obtain ⟨x,rfl⟩ := P.projCut_surj b y
  rw [restrictStage_mk]
  exact P.cutMap_mk h x

theorem restrictStage_comp : (F.thenMap G).restrictStage h'' =
    (F.restrictStage h').thenMap (G.restrictStage h'') := by
  apply StrictDG.ext
  intro y
  obtain ⟨x,rfl⟩ := P.projCut_surj b y
  change ((F.thenMap G).restrictStage h'').alg (P.projCut b x) =
    (G.restrictStage h'').alg ((F.restrictStage h').alg (P.projCut b x))
  rw [restrictStage_mk,restrictStage_mk]
  exact (congrArg (fun f => f.alg (F.alg (P.projCut c x))) (G.restrictStage_square h' h'')).symm

theorem restrictStage_trans (e : b ≤ a) :
    (F.restrictStage h').restrictStage e = F.restrictStage (h'.trans e) := by
  apply StrictDG.ext
  intro y
  obtain ⟨x,rfl⟩ := P.projCut_surj a y
  rw [restrictStage_mk,restrictStage_mk,restrictStage_mk,cutMap_comp]

theorem restrictStage_self (F : StrictDG (P.truncW c) (P.truncD c)
    (P'.truncW c) (P'.truncD c)) : F.restrictStage (le_refl c) = F := by
  apply StrictDG.ext
  intro y
  obtain ⟨x,rfl⟩ := P.projCut_surj c y
  rw [restrictStage_mk,cutMap_id]

theorem restrictStage_project (J : StrictDG P.weight P.dQ P'.weight P'.dQ) :
    (J.project c).restrictStage h = J.project b := by
  apply StrictDG.ext
  intro y
  obtain ⟨x,rfl⟩ := P.projCut_surj b y
  rw [restrictStage_mk,project_mk,cutMap_mk,project_mk]

theorem restrictStage_H (i : ℤ) (x : At.H (P.truncW c) (P.truncD c) i) :
    (F.restrictStage h').onH i (P.cohomologyMap h i x) =
      P'.cohomologyMap h' i (F.onH i x) := by
  rw [← stepArrow_H,← stepArrow_H,← thenMap_H,F.restrictStage_square h h',thenMap_H]

include h in
theorem restrictStage_H_iff (i : ℤ) (hi : b ≤ i) :
    Function.Bijective ((F.restrictStage h').onH i) ↔ Function.Bijective (F.onH i) := by
  refine (Function.Bijective.of_comp_iff _ (P.cohomologyMap_bijective h i hi)).symm.trans ?_
  rw [show ((F.restrictStage h').onH i) ∘ (P.cohomologyMap h i) =
    (P'.cohomologyMap h' i) ∘ (F.onH i) from funext (F.restrictStage_H h h' i)]
  exact Function.Bijective.of_comp_iff' (P'.cohomologyMap_bijective h' i hi) _

include h in
theorem restrictStage_quasi_iff :
    (F.restrictStage h').QuasiIso ↔ ∀ i, b ≤ i → Function.Bijective (F.onH i) := by
  constructor
  · exact fun hf i hi => (F.restrictStage_H_iff h h' i hi).mp (hf i)
  · intro hf i
    rcases le_or_gt b i with hi|hi
    · exact (F.restrictStage_H_iff h h' i hi).mpr (hf i hi)
    letI := P.cohomology_below b i hi
    letI := P'.cohomology_below b i hi
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

include h in
theorem restrictStage_quasi (hf : F.QuasiIso) : (F.restrictStage h').QuasiIso :=
  (F.restrictStage_quasi_iff h h').mpr (fun i _ => hf i)

#print axioms restrictStage_unique
#print axioms restrictStage_comp
#print axioms restrictStage_trans
#print axioms restrictStage_project
#print axioms restrictStage_quasi_iff
end StrictDG
end HigherReconstruction.HHBarMap.DGSide


