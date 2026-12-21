import WalkCalendar

namespace YuWeightedBurning

private theorem exists_covering_interval (W k i : ℕ) (hi : i < walkCapacity W k) :
    ∃ j < k, walkCapacity W j ≤ i ∧ i < walkCapacity W (j + 1) := by
  induction k with
  | zero => simp [walkCapacity] at hi
  | succ k ih =>
    by_cases before : i < walkCapacity W k
    · obtain ⟨j, hj, lower, upper⟩ := ih before
      exact ⟨j, by omega, lower, upper⟩
    · exact ⟨k, Nat.lt_succ_self _, by omega, hi⟩

/-- Reserve round one for an extra source. The remaining rounds cover the walk. -/
theorem legal_calendar_of_first_source_and_walk {V : Type*} {G : SimpleGraph V}
    {w : V → ℕ} {W m k : ℕ} (hub : V) (f : ℕ → V)
    (steps : ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)))
    (delay : ∀ v, w v ≤ W) (hhub : 1 + w hub ≤ k)
    (covers : ∀ v, v = hub ∨ G.Adj hub v ∨ ∃ i < m, f i = v)
    (capacity : m ≤ walkCapacity W (k - 1)) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  let S : Calendar V := fun t =>
    if t = 0 then some hub else
      some (f (walkCapacity W (k - 1 - t) + (k - 1 - t) / W))
  apply (completes_iff_legal_completes G w k).mp
  refine ⟨S, fun v => ?_⟩
  rcases covers v with rfl | edge | ⟨i, hi, rfl⟩
  · exact .source (t := 0) (by simp [S]) (by omega)
  · exact .transmit (.source (t := 0) (by simp [S]) le_rfl) edge hhub
  · obtain ⟨j, hj, lower, upper⟩ := exists_covering_interval W (k - 1) i
      (hi.trans_le capacity)
    let center := walkCapacity W j + j / W
    rw [walkCapacity_succ] at upper
    refine reach_of_center (center := center) steps delay (by omega : j < k) ?_ ?_ ?_
    · have htime : k - 1 - j ≠ 0 := by omega
      have hflip : k - 1 - (k - 1 - j) = j := by omega
      simp [S, htime, hflip, center]
    · dsimp [center]
      omega
    · dsimp [center]
      omega

theorem delayThree_of_first_source_and_walk {V : Type*} [Fintype V]
    {G : SimpleGraph V} {w : V → ℕ} (hmax : maximumDelay w = 3)
    (hub : V) (f : ℕ → V)
    (steps : ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)))
    {m : ℕ} (covers : ∀ v, v = hub ∨ G.Adj hub v ∨ ∃ i < m, f i = v)
    (hhub : 1 + w hub ≤ Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * 3)))
    (capacity : m ≤ walkCapacity 3 (Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * 3)) - 1)) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S (Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * (maximumDelay w : ℝ)))) := by
  have hdelay (v : V) : w v ≤ 3 := by
    rw [← hmax]
    exact Finset.le_sup (f := w) (Finset.mem_univ v)
  simpa [hmax] using legal_calendar_of_first_source_and_walk hub f steps hdelay hhub covers capacity

end YuWeightedBurning
