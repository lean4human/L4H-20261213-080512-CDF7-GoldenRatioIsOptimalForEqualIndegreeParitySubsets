import Mathlib

def indegreeParityIsTournament {n : ℕ} (arc : Fin n → Fin n → Prop) : Prop :=
  (∀ u, ¬ arc u u) ∧ ∀ u v, u ≠ v → (arc u v ↔ ¬ arc v u)

noncomputable def tournamentIndegree {n : ℕ} (arc : Fin n → Fin n → Prop)
    (s : Finset (Fin n)) (u : Fin n) : ℕ := by
  classical
  exact (s.filter fun v => arc v u).card

noncomputable def tournamentEqualIndegreeParitySubsets {n : ℕ}
    (arc : Fin n → Fin n → Prop) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Fin n)).powerset.filter fun s =>
    ∀ u ∈ s, ∀ v ∈ s, tournamentIndegree arc s u % 2 = tournamentIndegree arc s v % 2

def wishpool_target_prop : Prop :=
  ∀ b : ℝ, 0 < b → b < (1 + Real.sqrt 5) / 2 → ∀ C : ℝ,
    ∃ (n : ℕ) (arc : Fin n → Fin n → Prop),
      indegreeParityIsTournament arc ∧
        C * b ^ n < ((tournamentEqualIndegreeParitySubsets arc).card : ℝ)
