import WalkCalendar

namespace YuWeightedBurning

private def crossWidth (j : ℕ) : ℕ := 2 * (j / 3) + 1

private def freeSlots (k : ℕ) : Finset ℕ := Finset.range k \ {0, 1, 6}

private def slotTotal (S : Finset ℕ) : ℕ := ∑ j ∈ S, crossWidth j

private theorem slots_succ {k : ℕ} (late : 7 ≤ k) :
    freeSlots (k + 1) = insert k (freeSlots k) := by
  ext j
  simp [freeSlots, Finset.mem_range]
  omega

private theorem free_total (k : ℕ) (late : 7 ≤ k) :
    slotTotal (freeSlots k) + 7 = walkCapacity 3 k := by
  induction k, late using Nat.le_induction with
  | base => decide
  | succ k late ih =>
    have fresh : k ∉ freeSlots k := by simp [freeSlots]
    rw [slots_succ late, slotTotal, Finset.sum_insert fresh, walkCapacity_succ]
    change crossWidth k + slotTotal (freeSlots k) + 7 =
      walkCapacity 3 k + crossWidth k
    omega

private theorem free_width_bound (k : ℕ) (late : 7 ≤ k) :
    crossWidth k ≤ slotTotal (freeSlots k) + 2 := by
  let q := k / 3
  have q2 : 2 ≤ q := by dsimp [q]; omega
  have hmul : 3 * q ≤ k := by dsimp [q]; omega
  have oldCap : 3 * q ^ 2 ≤ walkCapacity 3 k := by
    have square := (Nat.pow_le_pow_left hmul 2).trans
      (sq_le_weighted_walkCapacity (by decide : 0 < 3) k)
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
    exact (show 3 * (3 * q ^ 2) = (3 * q) ^ 2 by ring).le.trans square
  have growth := Nat.mul_le_mul_right (3 * q) q2
  have extra : 2 * q + 6 ≤ 3 * q ^ 2 := by nlinarith only [growth, q2]
  have sum := free_total k late
  change 2 * q + 1 ≤ slotTotal (freeSlots k) + 2
  omega

private theorem choose_free_slots (k : ℕ) (late : 7 ≤ k) :
    ∀ x ≤ slotTotal (freeSlots k),
      ∃ S ⊆ freeSlots k, x ≤ slotTotal S ∧ slotTotal S ≤ x + 1 := by
  induction k, late using Nat.le_induction with
  | base =>
    intro x hx
    have cap : slotTotal (freeSlots 7) = 10 := by decide
    have small : ∀ x : Fin 11, ∃ S : Finset (Fin 7),
        (∀ j ∈ S, j.val ≠ 0 ∧ j.val ≠ 1 ∧ j.val ≠ 6) ∧
        x.val ≤ ∑ j ∈ S, crossWidth j.val ∧
          (∑ j ∈ S, crossWidth j.val) ≤ x.val + 1 := by decide
    obtain ⟨S, restriction, lo, hi⟩ := small ⟨x, by omega⟩
    let embedding : Fin 7 ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    refine ⟨S.map embedding, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨a, b, c⟩ := restriction z hz
      simp [freeSlots, embedding, z.isLt, a, b, c]
    · simpa [slotTotal, embedding] using lo
    · simpa [slotTotal, embedding] using hi
  | succ k late ih =>
    intro x hx
    rw [slots_succ late] at hx ⊢
    have fresh : k ∉ freeSlots k := by simp [freeSlots]
    have sums : slotTotal (insert k (freeSlots k)) =
        slotTotal (freeSlots k) + crossWidth k := by
      simp [slotTotal, fresh, Nat.add_comm]
    rw [sums] at hx
    by_cases prior : x ≤ slotTotal (freeSlots k)
    · obtain ⟨S, sub, lo, hi⟩ := ih x prior
      exact ⟨S, sub.trans (Finset.subset_insert _ _), lo, hi⟩
    by_cases first : x < crossWidth k
    · have h := free_width_bound k late
      refine ⟨{k}, by simp, ?_, ?_⟩ <;> simp [slotTotal] <;> omega
    · obtain ⟨S, sub, lo, hi⟩ := ih (x - crossWidth k) (by omega)
      have outside : k ∉ S := fun h => fresh (sub h)
      refine ⟨insert k S, Finset.insert_subset_insert _ sub, ?_, ?_⟩
      · simp [slotTotal, outside]
        change x ≤ crossWidth k + slotTotal S
        omega
      · simp [slotTotal, outside]
        change crossWidth k + slotTotal S ≤ x + 1
        omega

private theorem split_free_slots {k n a : ℕ} (late : 7 ≤ k) (_enough : 3 ≤ n)
    (index : a < n) (budget : n + 4 ≤ walkCapacity 3 k) :
    ∃ L ⊆ freeSlots k, a - 2 ≤ slotTotal L ∧ n - (a + 3) ≤ slotTotal (freeSlots k \ L) := by
  have sum := free_total k late
  by_cases first : a ≤ 2
  · refine ⟨∅, Finset.empty_subset _, by omega, ?_⟩
    simp only [Finset.sdiff_empty]
    omega
  by_cases last : n ≤ a + 3
  · refine ⟨freeSlots k, le_rfl, by omega, ?_⟩
    simp [last, slotTotal]
  obtain ⟨L, sub, lo, hi⟩ := choose_free_slots k late (a - 2) (by omega)
  refine ⟨L, sub, lo, ?_⟩
  have parts : slotTotal (freeSlots k \ L) + slotTotal L = slotTotal (freeSlots k) :=
    Finset.sum_sdiff sub
  omega

private def slotPrefix (S : Finset ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, if j ∈ S then crossWidth j else 0

private theorem prefix_eq_total {S : Finset ℕ} {k : ℕ} (sub : S ⊆ Finset.range k) :
    slotPrefix S k = slotTotal S := by
  have filter_eq : (Finset.range k).filter (fun j => j ∈ S) = S := by
    ext j
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2
    · exact fun h => Finset.mem_filter.mpr ⟨sub h, h⟩
  rw [slotPrefix, ← Finset.sum_filter, filter_eq, slotTotal]

private theorem exists_prefix_slot (S : Finset ℕ) (k i : ℕ) (hi : i < slotPrefix S k) :
    ∃ j < k, j ∈ S ∧ slotPrefix S j ≤ i ∧ i < slotPrefix S j + crossWidth j := by
  induction k with
  | zero => simp [slotPrefix] at hi
  | succ k ih =>
    by_cases earlier : i < slotPrefix S k
    · obtain ⟨j, hj, rest⟩ := ih earlier
      exact ⟨j, by omega, rest⟩
    · have step : slotPrefix S (k + 1) =
          slotPrefix S k + if k ∈ S then crossWidth k else 0 := by
        apply Finset.sum_range_succ
      rw [step] at hi
      by_cases belongs : k ∈ S
      · exact ⟨k, by omega, belongs, by omega, by simpa [belongs] using hi⟩
      · simp [belongs] at hi
        contradiction

/-- The radius-two slot covers one adjacent two-vertex arm and part of the
walk. Two singleton slots cover the other two extra vertices. -/
theorem delay_three_of_walk_and_four_extra_vertices {V : Type*} {G : SimpleGraph V}
    {w : V → ℕ} {k n a : ℕ} (late : 7 ≤ k) (enough : 3 ≤ n) (index : a < n)
    (walk : ℕ → V) (steps : ∀ i, walk i = walk (i + 1) ∨ G.Adj (walk i) (walk (i + 1)))
    (delays : ∀ v, w v ≤ 3) (u v x y : V)
    (cross : G.Adj (walk a) u) (arm : G.Adj u v)
    (covers : ∀ z, z = u ∨ z = v ∨ z = x ∨ z = y ∨ ∃ i < n, walk i = z)
    (budget : n + 4 ≤ walkCapacity 3 k) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  classical
  obtain ⟨L, leftSub, leftSize, rightSize⟩ := split_free_slots late enough index budget
  let R := freeSlots k \ L
  change n - (a + 3) ≤ slotTotal R at rightSize
  have inRange : freeSlots k ⊆ Finset.range k := Finset.sdiff_subset
  have rightSub : R ⊆ freeSlots k := Finset.sdiff_subset
  have leftPrefix := prefix_eq_total (leftSub.trans inRange)
  have rightPrefix := prefix_eq_total (rightSub.trans inRange)
  let start (j : ℕ) :=
    if j = 0 then x else if j = 1 then y else if j = 6 then walk a else
      if j ∈ L then walk (slotPrefix L j + j / 3)
      else walk (a + 3 + slotPrefix R j + j / 3)
  let S : Calendar V := fun t => some (start (k - 1 - t))
  have fromSlot (j : ℕ) (hj : j < k) : S (k - 1 - j) = some (start j) := by
    have flip : k - 1 - (k - 1 - j) = j := by omega
    simp [S, flip]
  have source6 : S (k - 1 - 6) = some (walk a) := by
    simpa [start] using fromSlot 6 (by omega)
  have hub : ActiveBy G w S (k - 6) (walk a) := .source source6 (by omega)
  have hitU : ActiveBy G w S (k - 3) u := .transmit hub cross (by have := delays (walk a); omega)
  have hitV : ActiveBy G w S k v := .transmit hitU arm (by have := delays u; omega)
  have hitU' : ActiveBy G w S k u := .transmit hub cross (by have := delays (walk a); omega)
  have hx : ActiveBy G w S k x := .source (by simpa [start] using fromSlot 0 (by omega)) (by omega)
  have hy : ActiveBy G w S k y := .source (by simpa [start] using fromSlot 1 (by omega)) (by omega)
  apply (completes_iff_legal_completes G w k).mp
  refine ⟨S, fun z => ?_⟩
  rcases covers z with rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩
  · exact hitU'
  · exact hitV
  · exact hx
  · exact hy
  · by_cases left : i < a - 2
    · have within : i < slotPrefix L k := by rw [leftPrefix]; omega
      obtain ⟨j, hj, belongs, lo, hi⟩ := exists_prefix_slot L k i within
      have hfree := leftSub belongs
      have notReserved : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 6 := by
        simpa [freeSlots] using (Finset.mem_sdiff.mp hfree).2
      have source : S (k - 1 - j) = some (walk (slotPrefix L j + j / 3)) := by
        simpa [start, belongs, notReserved.1, notReserved.2.1, notReserved.2.2] using fromSlot j hj
      exact reach_of_center steps delays hj source (by unfold crossWidth at hi; omega) (by omega)
    · by_cases right : a + 3 ≤ i
      · have within : i - (a + 3) < slotPrefix R k := by rw [rightPrefix]; omega
        obtain ⟨j, hj, belongs, lo, hi⟩ := exists_prefix_slot R k (i - (a + 3)) within
        have hfree := rightSub belongs
        have notReserved : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 6 := by
          simpa [freeSlots] using (Finset.mem_sdiff.mp hfree).2
        have outside : j ∉ L := (Finset.mem_sdiff.mp belongs).2
        have source : S (k - 1 - j) = some (walk (a + 3 + slotPrefix R j + j / 3)) := by
          simpa [start, outside, notReserved.1, notReserved.2.1, notReserved.2.2] using fromSlot j hj
        exact reach_of_center steps delays hj source (by unfold crossWidth at hi; omega) (by omega)
      · exact reach_of_center steps delays (by omega) source6 (by omega) (by omega)

private theorem walk_cross {V : Type*} {G : SimpleGraph V} (P : V → Prop)
    {a b : V} (walk : G.Walk a b) (start : P a) (finish : ¬ P b) :
    ∃ x y, P x ∧ ¬ P y ∧ G.Adj x y := by
  classical
  induction walk with
  | nil => contradiction
  | @cons x y z edge rest ih =>
    by_cases middle : P y
    · exact ih middle finish
    · exact ⟨x, y, start, middle, edge⟩

/-- In a connected graph the spine has an edge to one of the two pairs. -/
theorem delay_three_of_walk_and_two_pairs {V : Type*} {G : SimpleGraph V}
    {w : V → ℕ} {k n : ℕ} (connected : G.Connected)
    (late : 7 ≤ k) (enough : 3 ≤ n)
    (walk : ℕ → V) (steps : ∀ i, walk i = walk (i + 1) ∨ G.Adj (walk i) (walk (i + 1)))
    (delays : ∀ v, w v ≤ 3) (u v x y : V)
    (firstPair : G.Adj u v) (secondPair : G.Adj x y)
    (outside : ∀ i < n, walk i ≠ u)
    (covers : ∀ z, z = u ∨ z = v ∨ z = x ∨ z = y ∨ ∃ i < n, walk i = z)
    (budget : n + 4 ≤ walkCapacity 3 k) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  classical
  let onWalk (z : V) := ∃ i < n, walk i = z
  have origin : onWalk (walk 0) := ⟨0, by omega, rfl⟩
  have absent : ¬ onWalk u := fun ⟨i, hi, equal⟩ => outside i hi equal
  obtain ⟨s, t, ⟨i, hi, rfl⟩, notOnWalk, edge⟩ :=
    walk_cross onWalk (Classical.choice (connected (walk 0) u)) origin absent
  rcases covers t with hu | hv | hx | hy | onSpine
  · subst t
    exact delay_three_of_walk_and_four_extra_vertices late enough hi walk steps delays u v x y
      edge firstPair covers budget
  · subst t
    exact delay_three_of_walk_and_four_extra_vertices late enough hi walk steps delays v u x y
      edge firstPair.symm (fun z => by have hz := covers z; tauto) budget
  · subst t
    exact delay_three_of_walk_and_four_extra_vertices late enough hi walk steps delays x y u v
      edge secondPair (fun z => by have hz := covers z; tauto) budget
  · subst t
    exact delay_three_of_walk_and_four_extra_vertices late enough hi walk steps delays y x u v
      edge secondPair.symm (fun z => by have hz := covers z; tauto) budget
  · exact False.elim (notOnWalk onSpine)

end YuWeightedBurning

#print axioms YuWeightedBurning.delay_three_of_walk_and_four_extra_vertices
#print axioms YuWeightedBurning.delay_three_of_walk_and_two_pairs
