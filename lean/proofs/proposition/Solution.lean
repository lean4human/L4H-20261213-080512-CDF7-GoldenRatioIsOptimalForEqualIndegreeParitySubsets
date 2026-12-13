-- trureturing-ref: d0c8915c554a5623badd67533bcf3850785be683
import Target
import D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity

private def parityTournamentArc {n : ℕ} (u v : Fin n) : Prop :=
  (u.val < v.val ∧ u.val % 2 = v.val % 2) ∨
    (v.val < u.val ∧ u.val % 2 ≠ v.val % 2)

private theorem parityTournament_isTournament (n : ℕ) :
    indegreeParityIsTournament (@parityTournamentArc n) := by
  constructor
  · intro u
    simp [parityTournamentArc]
  · intro u v huv
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    unfold parityTournamentArc
    omega

private theorem parityTournament_indegree {n : ℕ} (s : Finset (Fin n)) (u : Fin n) :
    tournamentIndegree parityTournamentArc s u =
      EqualIndegreeParity.Parity.inducedIndegree s u := by
  classical
  unfold tournamentIndegree EqualIndegreeParity.Parity.inducedIndegree
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  unfold parityTournamentArc
  first
  | rfl
  | change _ ↔ (if v.val % 2 = u.val % 2 then v.val < u.val else u.val < v.val)
    split_ifs <;> omega
  | change _ ↔
      ((v.val % 2 = u.val % 2 ∧ v.val < u.val) ∨
        (v.val % 2 ≠ u.val % 2 ∧ u.val < v.val))
    omega

private theorem parityTournament_subsets (n : ℕ) :
    tournamentEqualIndegreeParitySubsets (@parityTournamentArc n) =
      EqualIndegreeParity.equalParitySubsets n := by
  classical
  unfold tournamentEqualIndegreeParitySubsets EqualIndegreeParity.equalParitySubsets
  ext s
  simp only [Finset.mem_filter, EqualIndegreeParity.HasEqualIndegreeParity,
    parityTournament_indegree]

theorem wishpool_solution : wishpool_target_prop := by
  intro b hb hphi C
  obtain ⟨n, _, _, hcount⟩ :=
    EqualIndegreeParity.exists_odd_card_equalParitySubsets_gt_mul_pow hb hphi C
  have hbound :
      C * b ^ n < ((tournamentEqualIndegreeParitySubsets (@parityTournamentArc n)).card : ℝ) := by
    simpa only [parityTournament_subsets] using hcount
  exact ⟨n, parityTournamentArc, parityTournament_isTournament n, hbound⟩
