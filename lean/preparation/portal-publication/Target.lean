import Mathlib

/-- Definition 2.1 for real matrices whose support is contained in the prescribed arcs. -/
def MichelNoAngle.attainableAngles {N : ℕ} (arc : Fin N → Fin N → Prop) : Set ℝ :=
  {θ | 0 < θ ∧ θ < Real.pi ∧
    ∃ A : Matrix (Fin N) (Fin N) ℝ,
      (∀ src dst, ¬ arc src dst → A dst src = 0) ∧
      Complex.exp ((θ : ℂ) * Complex.I) ∈ spectrum ℂ (A.map (fun x => (x : ℂ)))}

/-- The witness lists the distinct vertices of a directed cycle of length at least two. -/
def MichelNoAngle.hasCycleOfLengthAtLeastTwo {N : ℕ} (arc : Fin N → Fin N → Prop) : Prop :=
  ∃ (k : ℕ) (vertex : Fin (k + 2) → Fin N),
    Function.Injective vertex ∧
      ∀ i : Fin (k + 2),
        arc (vertex i) (vertex ⟨(i.val + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos (k + 1))⟩)

def wishpool_target_prop : Prop :=
  ∀ (N : ℕ) (arc : Fin N → Fin N → Prop), 0 < N →
    (MichelNoAngle.attainableAngles arc = ∅ ↔ ¬ MichelNoAngle.hasCycleOfLengthAtLeastTwo arc)
