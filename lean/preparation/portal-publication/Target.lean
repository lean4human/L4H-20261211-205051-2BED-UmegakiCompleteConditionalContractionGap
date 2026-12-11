import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Data.Matrix.Composition

open scoped BigOperators CStarAlgebra ComplexOrder MatrixOrder

/-- A density matrix may be singular. -/
def HGNWUmegakiGap.State (A : Type) [Fintype A] [DecidableEq A] :=
  {ρ : CStarMatrix A A ℂ // 0 ≤ ρ ∧ Matrix.trace ρ = 1}

def HGNWUmegakiGap.TracePreserving {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : CompletelyPositiveMap (CStarMatrix A A ℂ) (CStarMatrix B B ℂ)) : Prop :=
  ∀ X : CStarMatrix A A ℂ, Matrix.trace (Φ X) = Matrix.trace X

open HGNWUmegakiGap

noncomputable def HGNWUmegakiGap.blocks (R A : Type)
    [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] :
    CStarMatrix R R (CStarMatrix A A ℂ) ≃⋆ₐ[ℂ] CStarMatrix (R × A) (R × A) ℂ :=
  StarAlgEquiv.ofAlgEquiv
    ((CStarMatrix.ofMatrixStarAlgEquiv (n := R)).symm.toAlgEquiv.trans
      ((Matrix.compAlgEquiv R A ℂ ℂ).trans
        (CStarMatrix.ofMatrixStarAlgEquiv (n := R × A)).toAlgEquiv))
    (by
      intro X
      ext ⟨i, a⟩ ⟨j, b⟩
      change (star X) i j a b = star (X j i b a)
      rw [CStarMatrix.star_apply, CStarMatrix.star_apply])

/-- Apply the channel entrywise to the reference-indexed blocks. -/
noncomputable def HGNWUmegakiGap.jointOutput {R A B : Type}
    [Fintype R] [DecidableEq R]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : CompletelyPositiveMap (CStarMatrix A A ℂ) (CStarMatrix B B ℂ))
    (hΦ : TracePreserving Φ) (ρ : State (R × A)) : State (R × B) := by
  let X := (blocks R A).symm ρ.val
  have hX : 0 ≤ X := map_nonneg (blocks R A).symm ρ.property.1
  refine ⟨blocks R B (X.map Φ), ?_, ?_⟩
  · exact map_nonneg (blocks R B) (CompletelyPositiveMap.map_cstarMatrix_nonneg Φ X hX)
  · calc
      Matrix.trace (blocks R B (X.map Φ)) = ∑ i : R, Matrix.trace (Φ (X i i)) := by
        change (∑ p : R × B, (blocks R B (X.map Φ)) p p) =
          ∑ i : R, ∑ b : B, Φ (X i i) b b
        rw [Fintype.sum_prod_type] <;> rfl
      _ = ∑ i : R, Matrix.trace (X i i) := by
        exact Finset.sum_congr rfl (fun i _ => hΦ (X i i))
      _ = Matrix.trace ρ.val := by
        change (∑ i : R, ∑ a : A, ρ.val (i, a) (i, a)) =
          ∑ p : R × A, ρ.val p p
        rw [Fintype.sum_prod_type]
      _ = 1 := ρ.property.2

/-- Trace out the channel input, retaining the reference state. -/
noncomputable def HGNWUmegakiGap.marginal {R A : Type}
    [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
    (ρ : State (R × A)) : State R := by
  let X := CStarMatrix.ofMatrix.symm ρ.val
  let M : Matrix R R ℂ := fun i j => ∑ a : A, X (i, a) (j, a)
  refine ⟨CStarMatrix.ofMatrix M, ?_, ?_⟩
  · have hX : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
        (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm ρ.property.1)
    have hM : M = ∑ a : A, X.submatrix (fun i => (i, a)) (fun j => (j, a)) := by
      ext i j
      simp [M, Matrix.sum_apply, Matrix.submatrix_apply]
    apply map_nonneg CStarMatrix.ofMatrixStarAlgEquiv
    apply Matrix.PosSemidef.nonneg
    rw [hM]
    exact Matrix.posSemidef_sum _ (fun a _ => hX.submatrix (fun i => (i, a)))
  · change (∑ i : R, ∑ a : A, ρ.val (i, a) (i, a)) = 1
    have htrace : (∑ p : R × A, ρ.val p p) = 1 := ρ.property.2
    rw [Fintype.sum_prod_type] at htrace
    exact htrace

/-- Reverse inclusion of the nullspaces is inclusion of the supports. -/
def HGNWUmegakiGap.supportContained {A : Type} [Fintype A] [DecidableEq A]
    (ρ σ : State A) : Prop :=
  {v : A → ℂ | Matrix.mulVec σ.val v = 0} ⊆
    {v : A → ℂ | Matrix.mulVec ρ.val v = 0}

/-- The trace-log expression on pairs with finite Umegaki relative entropy. -/
noncomputable def HGNWUmegakiGap.finiteEntropy {A : Type} [Fintype A] [DecidableEq A]
    (ρ σ : State A) : ℝ :=
  (Matrix.trace (ρ.val * (CFC.log ρ.val - CFC.log σ.val))).re

noncomputable def HGNWUmegakiGap.conditionalDeficit {R A : Type}
    [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
    (ρ σ : State (R × A)) : ℝ :=
  finiteEntropy ρ σ - finiteEntropy (marginal ρ) (marginal σ)

noncomputable def HGNWUmegakiGap.completeRatios {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : CompletelyPositiveMap (CStarMatrix A A ℂ) (CStarMatrix B B ℂ))
    (hΦ : TracePreserving Φ) : Set ℝ :=
  {x | ∃ (R : Type) (fR : Fintype R) (dR : DecidableEq R),
    letI := fR
    letI := dR
    ∃ ρ σ : State (R × A),
      supportContained ρ σ ∧ marginal ρ = marginal σ ∧ 0 < finiteEntropy ρ σ ∧
      x = finiteEntropy (jointOutput Φ hΦ ρ) (jointOutput Φ hΦ σ) / finiteEntropy ρ σ}

noncomputable def HGNWUmegakiGap.conditionalRatios {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : CompletelyPositiveMap (CStarMatrix A A ℂ) (CStarMatrix B B ℂ))
    (hΦ : TracePreserving Φ) : Set ℝ :=
  {x | ∃ (R : Type) (fR : Fintype R) (dR : DecidableEq R),
    letI := fR
    letI := dR
    ∃ ρ σ : State (R × A),
      supportContained ρ σ ∧ 0 < conditionalDeficit ρ σ ∧
      x = conditionalDeficit (jointOutput Φ hΦ ρ) (jointOutput Φ hΦ σ) /
        conditionalDeficit ρ σ}

def wishpool_target_prop : Prop :=
  ∃ (A B : Type) (fA : Fintype A) (dA : DecidableEq A)
    (fB : Fintype B) (dB : DecidableEq B),
    letI := fA
    letI := dA
    letI := fB
    letI := dB
    ∃ (Φ : CompletelyPositiveMap (CStarMatrix A A ℂ) (CStarMatrix B B ℂ))
      (hΦ : TracePreserving Φ),
      sSup (insert 0 (HGNWUmegakiGap.completeRatios Φ hΦ)) <
        sSup (insert 0 (HGNWUmegakiGap.conditionalRatios Φ hΦ))
