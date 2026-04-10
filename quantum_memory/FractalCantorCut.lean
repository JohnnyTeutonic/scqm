import quantum_memory.FractalIsoperimetric_clean

def cantorRowCrossings (k : ℕ) (T : Finset (ℕ × ℕ)) : ℕ :=
  (leftRightCantorBoundaryIndices k T).card

def cantorColCrossings (k : ℕ) (T : Finset (ℕ × ℕ)) : ℕ :=
  (topBottomCantorBoundaryIndices k T).card

def topOuterCantorRowBoundaryIndices (k : ℕ) (T : Finset (ℕ × ℕ)) : Finset ℕ :=
  (cantorRows k).filter fun r =>
    ((r, 0) ∈ blockSlice k (0 : Fin 8) T) ≠
      ((r, 3 ^ k - 1) ∈ blockSlice k (2 : Fin 8) T)

def bottomOuterCantorRowBoundaryIndices (k : ℕ) (T : Finset (ℕ × ℕ)) : Finset ℕ :=
  (cantorRows k).filter fun r =>
    ((r, 0) ∈ blockSlice k (5 : Fin 8) T) ≠
      ((r, 3 ^ k - 1) ∈ blockSlice k (7 : Fin 8) T)

theorem mem_blockSlice_fin0_left_iff
    (k : ℕ) (T : Finset (ℕ × ℕ)) {r : ℕ}
    (hr : r ∈ cantorRows k) :
    (r, 0) ∈ blockSlice k (0 : Fin 8) T ↔ (r, 0) ∈ T := by
  have hcell : (r, 0) ∈ carpetCells k := by
    exact mem_carpetCells_of_mem_cantorRows k hr
      (pow_pos (by norm_num : 0 < (3 : ℕ)) k)
  simp [blockSlice, blockTranslate, hcell]

theorem mem_blockSlice_fin2_right_iff
    (k : ℕ) (T : Finset (ℕ × ℕ)) {r : ℕ}
    (hr : r ∈ cantorRows k) :
    (r, 3 ^ k - 1) ∈ blockSlice k (2 : Fin 8) T ↔ (r, 3 ^ (k + 1) - 1) ∈ T := by
  have hpos : 0 < 3 ^ k := pow_pos (by norm_num : 0 < (3 : ℕ)) k
  have hlt : 3 ^ k - 1 < 3 ^ k := by
    exact Nat.sub_lt_self (by norm_num : 0 < (1 : ℕ)) hpos
  have hcell : (r, 3 ^ k - 1) ∈ carpetCells k :=
    mem_carpetCells_of_mem_cantorRows k hr hlt
  have hEq : blockTranslate k (2 : Fin 8) (r, 3 ^ k - 1) = (r, 3 ^ (k + 1) - 1) := by
    ext <;> simp [blockTranslate, pow_succ, Nat.mul_comm]
    omega
  constructor
  · intro hx
    exact by
      have hx' : blockTranslate k (2 : Fin 8) (r, 3 ^ k - 1) ∈ T := (Finset.mem_filter.mp hx).2
      simpa [hEq] using hx'
  · intro hx
    exact Finset.mem_filter.mpr ⟨hcell, by simpa [hEq] using hx⟩

theorem mem_blockSlice_fin5_left_iff
    (k : ℕ) (T : Finset (ℕ × ℕ)) {r : ℕ}
    (hr : r ∈ cantorRows k) :
    (r, 0) ∈ blockSlice k (5 : Fin 8) T ↔ (r + 2 * 3 ^ k, 0) ∈ T := by
  have hcell : (r, 0) ∈ carpetCells k := by
    exact mem_carpetCells_of_mem_cantorRows k hr
      (pow_pos (by norm_num : 0 < (3 : ℕ)) k)
  have hEq : blockTranslate k (5 : Fin 8) (r, 0) = (r + 2 * 3 ^ k, 0) := by
    simp [blockTranslate]
  constructor
  · intro hx
    exact by
      have hx' : blockTranslate k (5 : Fin 8) (r, 0) ∈ T := (Finset.mem_filter.mp hx).2
      simpa [hEq] using hx'
  · intro hx
    exact Finset.mem_filter.mpr ⟨hcell, by simpa [hEq] using hx⟩

theorem mem_blockSlice_fin7_right_iff
    (k : ℕ) (T : Finset (ℕ × ℕ)) {r : ℕ}
    (hr : r ∈ cantorRows k) :
    (r, 3 ^ k - 1) ∈ blockSlice k (7 : Fin 8) T ↔
      (r + 2 * 3 ^ k, 3 ^ (k + 1) - 1) ∈ T := by
  have hpos : 0 < 3 ^ k := pow_pos (by norm_num : 0 < (3 : ℕ)) k
  have hlt : 3 ^ k - 1 < 3 ^ k := by
    exact Nat.sub_lt_self (by norm_num : 0 < (1 : ℕ)) hpos
  have hcell : (r, 3 ^ k - 1) ∈ carpetCells k :=
    mem_carpetCells_of_mem_cantorRows k hr hlt
  have hEq : blockTranslate k (7 : Fin 8) (r, 3 ^ k - 1) =
      (r + 2 * 3 ^ k, 3 ^ (k + 1) - 1) := by
    ext <;> simp [blockTranslate, pow_succ, Nat.mul_comm]
    omega
  constructor
  · intro hx
    exact by
      have hx' : blockTranslate k (7 : Fin 8) (r, 3 ^ k - 1) ∈ T := (Finset.mem_filter.mp hx).2
      simpa [hEq] using hx'
  · intro hx
    exact Finset.mem_filter.mpr ⟨hcell, by simpa [hEq] using hx⟩

theorem leftRightCantorBoundaryIndices_succ_eq_outerBlockUnion
    (k : ℕ) (T : Finset (ℕ × ℕ)) :
    leftRightCantorBoundaryIndices (k + 1) T =
      topOuterCantorRowBoundaryIndices k T ∪
        (bottomOuterCantorRowBoundaryIndices k T).image (fun r => r + 2 * 3 ^ k) := by
  classical
  ext r
  constructor
  · intro hr
    have hrCant : r ∈ cantorRows (k + 1) := (Finset.mem_filter.mp hr).1
    have hrneq : ((r, 0) ∈ T) ≠ ((r, 3 ^ (k + 1) - 1) ∈ T) := (Finset.mem_filter.mp hr).2
    have hrCases : r ∈ cantorRows k ∪ (cantorRows k).image (fun s => s + 2 * 3 ^ k) := by
      simpa [cantorRows] using hrCant
    rcases Finset.mem_union.mp hrCases with hrTop | hrBot
    · exact Finset.mem_union.mpr <| Or.inl <| Finset.mem_filter.mpr ⟨hrTop, by
        rw [mem_blockSlice_fin0_left_iff k T hrTop, mem_blockSlice_fin2_right_iff k T hrTop]
        exact hrneq⟩
    · rcases Finset.mem_image.mp hrBot with ⟨s, hs, rfl⟩
      exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_image.mpr ⟨s,
        Finset.mem_filter.mpr ⟨hs, by
          rw [mem_blockSlice_fin5_left_iff k T hs, mem_blockSlice_fin7_right_iff k T hs]
          simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hrneq⟩,
        rfl⟩
  · intro hr
    rcases Finset.mem_union.mp hr with htop | hbot
    · have hrTop : r ∈ cantorRows k := (Finset.mem_filter.mp htop).1
      have hrneq : ((r, 0) ∈ blockSlice k (0 : Fin 8) T) ≠
          ((r, 3 ^ k - 1) ∈ blockSlice k (2 : Fin 8) T) := (Finset.mem_filter.mp htop).2
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp [cantorRows, hrTop]
      · rw [mem_blockSlice_fin0_left_iff k T hrTop, mem_blockSlice_fin2_right_iff k T hrTop] at hrneq
        simpa using hrneq
    · rcases Finset.mem_image.mp hbot with ⟨s, hs, rfl⟩
      have hsCant : s ∈ cantorRows k := (Finset.mem_filter.mp hs).1
      have hsneq : ((s, 0) ∈ blockSlice k (5 : Fin 8) T) ≠
          ((s, 3 ^ k - 1) ∈ blockSlice k (7 : Fin 8) T) := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · have hsImg : s + 2 * 3 ^ k ∈ (cantorRows k).image (fun r => r + 2 * 3 ^ k) := by
          exact Finset.mem_image.mpr ⟨s, hsCant, rfl⟩
        simp [cantorRows, hsImg]
      · rw [mem_blockSlice_fin5_left_iff k T hsCant, mem_blockSlice_fin7_right_iff k T hsCant] at hsneq
        simpa [pow_succ, Nat.mul_comm] using hsneq

theorem cantorRowCrossings_succ_eq_topBottomOuterCardSum
    (k : ℕ) (T : Finset (ℕ × ℕ)) :
    cantorRowCrossings (k + 1) T =
      (topOuterCantorRowBoundaryIndices k T).card +
        (bottomOuterCantorRowBoundaryIndices k T).card := by
  classical
  unfold cantorRowCrossings
  rw [leftRightCantorBoundaryIndices_succ_eq_outerBlockUnion]
  have hdisj : Disjoint (topOuterCantorRowBoundaryIndices k T)
      ((bottomOuterCantorRowBoundaryIndices k T).image (fun r => r + 2 * 3 ^ k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro r hrTop hrBot
    have hrTopCant : r ∈ cantorRows k := (Finset.mem_filter.mp hrTop).1
    rcases Finset.mem_image.mp hrBot with ⟨s, hs, hEq⟩
    have hsCant : s ∈ cantorRows k := (Finset.mem_filter.mp hs).1
    have hrlt : r < 3 ^ k := mem_cantorRows_lt k hrTopCant
    have hslt : s < 3 ^ k := mem_cantorRows_lt k hsCant
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hinj : Function.Injective (fun r : ℕ => r + 2 * 3 ^ k) := by
    intro a b hab
    exact Nat.add_right_cancel hab
  have hcardImg :
      ((bottomOuterCantorRowBoundaryIndices k T).image (fun r => r + 2 * 3 ^ k)).card =
        (bottomOuterCantorRowBoundaryIndices k T).card := by
    simpa using
      (Finset.card_image_of_injective
        (s := bottomOuterCantorRowBoundaryIndices k T)
        (f := fun r : ℕ => r + 2 * 3 ^ k) hinj)
  simp [hcardImg]

theorem cantorRowCrossings_singleton_topLeft_one_vs_blockSlice_sum :
    cantorRowCrossings 1 ({(0, 0)} : Finset (ℕ × ℕ)) = 1 ∧
      (∑ i : Fin 8, cantorRowCrossings 0 (blockSlice 0 i ({(0, 0)} : Finset (ℕ × ℕ)))) = 0 := by
  native_decide

theorem not_universal_cantorRowCrossings_succ_eq_sum_blockSlice_rowCrossings :
    ¬ ∀ k : ℕ, ∀ T : Finset (ℕ × ℕ),
        cantorRowCrossings (k + 1) T =
          ∑ i : Fin 8, cantorRowCrossings k (blockSlice k i T) := by
  intro h
  have hcontra := h 0 ({(0, 0)} : Finset (ℕ × ℕ))
  rcases cantorRowCrossings_singleton_topLeft_one_vs_blockSlice_sum with ⟨hrow, hsum⟩
  rw [hrow, hsum] at hcontra
  exact Nat.one_ne_zero hcontra

def leftOuterCantorColBoundaryIndices (k : ℕ) (T : Finset (ℕ × ℕ)) : Finset ℕ :=
  (cantorRows k).filter fun c =>
    ((0, c) ∈ blockSlice k (0 : Fin 8) T) ≠
      ((3 ^ k - 1, c) ∈ blockSlice k (5 : Fin 8) T)

def rightOuterCantorColBoundaryIndices (k : ℕ) (T : Finset (ℕ × ℕ)) : Finset ℕ :=
  (cantorRows k).filter fun c =>
    ((0, c) ∈ blockSlice k (2 : Fin 8) T) ≠
      ((3 ^ k - 1, c) ∈ blockSlice k (7 : Fin 8) T)

theorem mem_blockSlice_fin0_top_iff
    (k : ℕ) (T : Finset (ℕ × ℕ)) {c : ℕ}
    (hc : c ∈ cantorRows k) :
    (0, c) ∈ blockSlice k (0 : Fin 8) T ↔ (0, c) ∈ T := by
  have hcell : (0, c) ∈ carpetCells k := by
    exact mem_carpetCells_of_mem_cantorCols k hc
      (pow_pos (by norm_num : 0 < (3 : ℕ)) k)
  simp [blockSlice, blockTranslate, hcell]

theorem mem_blockSlice_fin5_bottom_iff
    (k : ℕ) (T : Finset (ℕ × ℕ)) {c : ℕ}
    (hc : c ∈ cantorRows k) :
    (3 ^ k - 1, c) ∈ blockSlice k (5 : Fin 8) T ↔ (3 ^ (k + 1) - 1, c) ∈ T := by
  have hpos : 0 < 3 ^ k := pow_pos (by norm_num : 0 < (3 : ℕ)) k
  have hlt : 3 ^ k - 1 < 3 ^ k := by
    exact Nat.sub_lt_self (by norm_num : 0 < (1 : ℕ)) hpos
  have hcell : (3 ^ k - 1, c) ∈ carpetCells k :=
    mem_carpetCells_of_mem_cantorCols k hc hlt
  have hEq : blockTranslate k (5 : Fin 8) (3 ^ k - 1, c) = (3 ^ (k + 1) - 1, c) := by
    ext <;> simp [blockTranslate, pow_succ, Nat.mul_comm]
    omega
  constructor
  · intro hx
    exact by
      have hx' : blockTranslate k (5 : Fin 8) (3 ^ k - 1, c) ∈ T := (Finset.mem_filter.mp hx).2
      simpa [hEq] using hx'
  · intro hx
    exact Finset.mem_filter.mpr ⟨hcell, by simpa [hEq] using hx⟩

theorem mem_blockSlice_fin2_top_iff
    (k : ℕ) (T : Finset (ℕ × ℕ)) {c : ℕ}
    (hc : c ∈ cantorRows k) :
    (0, c) ∈ blockSlice k (2 : Fin 8) T ↔ (0, c + 2 * 3 ^ k) ∈ T := by
  have hcell : (0, c) ∈ carpetCells k := by
    exact mem_carpetCells_of_mem_cantorCols k hc
      (pow_pos (by norm_num : 0 < (3 : ℕ)) k)
  have hEq : blockTranslate k (2 : Fin 8) (0, c) = (0, c + 2 * 3 ^ k) := by
    simp [blockTranslate]
  constructor
  · intro hx
    exact by
      have hx' : blockTranslate k (2 : Fin 8) (0, c) ∈ T := (Finset.mem_filter.mp hx).2
      simpa [hEq] using hx'
  · intro hx
    exact Finset.mem_filter.mpr ⟨hcell, by simpa [hEq] using hx⟩

theorem mem_blockSlice_fin7_bottom_iff
    (k : ℕ) (T : Finset (ℕ × ℕ)) {c : ℕ}
    (hc : c ∈ cantorRows k) :
    (3 ^ k - 1, c) ∈ blockSlice k (7 : Fin 8) T ↔
      (3 ^ (k + 1) - 1, c + 2 * 3 ^ k) ∈ T := by
  have hpos : 0 < 3 ^ k := pow_pos (by norm_num : 0 < (3 : ℕ)) k
  have hlt : 3 ^ k - 1 < 3 ^ k := by
    exact Nat.sub_lt_self (by norm_num : 0 < (1 : ℕ)) hpos
  have hcell : (3 ^ k - 1, c) ∈ carpetCells k :=
    mem_carpetCells_of_mem_cantorCols k hc hlt
  have hEq : blockTranslate k (7 : Fin 8) (3 ^ k - 1, c) =
      (3 ^ (k + 1) - 1, c + 2 * 3 ^ k) := by
    ext <;> simp [blockTranslate, pow_succ, Nat.mul_comm, Nat.add_comm]
    omega
  constructor
  · intro hx
    exact by
      have hx' : blockTranslate k (7 : Fin 8) (3 ^ k - 1, c) ∈ T := (Finset.mem_filter.mp hx).2
      simpa [hEq] using hx'
  · intro hx
    exact Finset.mem_filter.mpr ⟨hcell, by simpa [hEq] using hx⟩

theorem topBottomCantorBoundaryIndices_succ_eq_outerBlockUnion
    (k : ℕ) (T : Finset (ℕ × ℕ)) :
    topBottomCantorBoundaryIndices (k + 1) T =
      leftOuterCantorColBoundaryIndices k T ∪
        (rightOuterCantorColBoundaryIndices k T).image (fun c => c + 2 * 3 ^ k) := by
  classical
  ext c
  constructor
  · intro hc
    have hcCant : c ∈ cantorRows (k + 1) := (Finset.mem_filter.mp hc).1
    have hcneq : ((0, c) ∈ T) ≠ ((3 ^ (k + 1) - 1, c) ∈ T) := (Finset.mem_filter.mp hc).2
    have hcCases : c ∈ cantorRows k ∪ (cantorRows k).image (fun s => s + 2 * 3 ^ k) := by
      simpa [cantorRows] using hcCant
    rcases Finset.mem_union.mp hcCases with hcLeft | hcRight
    · exact Finset.mem_union.mpr <| Or.inl <| Finset.mem_filter.mpr ⟨hcLeft, by
        rw [mem_blockSlice_fin0_top_iff k T hcLeft, mem_blockSlice_fin5_bottom_iff k T hcLeft]
        exact hcneq⟩
    · rcases Finset.mem_image.mp hcRight with ⟨s, hs, rfl⟩
      exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_image.mpr ⟨s,
        Finset.mem_filter.mpr ⟨hs, by
          rw [mem_blockSlice_fin2_top_iff k T hs, mem_blockSlice_fin7_bottom_iff k T hs]
          simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcneq⟩,
        rfl⟩
  · intro hc
    rcases Finset.mem_union.mp hc with hleft | hright
    · have hcLeft : c ∈ cantorRows k := (Finset.mem_filter.mp hleft).1
      have hcneq : ((0, c) ∈ blockSlice k (0 : Fin 8) T) ≠
          ((3 ^ k - 1, c) ∈ blockSlice k (5 : Fin 8) T) := (Finset.mem_filter.mp hleft).2
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp [cantorRows, hcLeft]
      · rw [mem_blockSlice_fin0_top_iff k T hcLeft, mem_blockSlice_fin5_bottom_iff k T hcLeft] at hcneq
        simpa using hcneq
    · rcases Finset.mem_image.mp hright with ⟨s, hs, rfl⟩
      have hsCant : s ∈ cantorRows k := (Finset.mem_filter.mp hs).1
      have hsneq : ((0, s) ∈ blockSlice k (2 : Fin 8) T) ≠
          ((3 ^ k - 1, s) ∈ blockSlice k (7 : Fin 8) T) := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · have hsImg : s + 2 * 3 ^ k ∈ (cantorRows k).image (fun c => c + 2 * 3 ^ k) := by
          exact Finset.mem_image.mpr ⟨s, hsCant, rfl⟩
        simp [cantorRows, hsImg]
      · rw [mem_blockSlice_fin2_top_iff k T hsCant, mem_blockSlice_fin7_bottom_iff k T hsCant] at hsneq
        simpa [pow_succ, Nat.mul_comm, Nat.add_comm] using hsneq

theorem cantorColCrossings_succ_eq_leftRightOuterCardSum
    (k : ℕ) (T : Finset (ℕ × ℕ)) :
    cantorColCrossings (k + 1) T =
      (leftOuterCantorColBoundaryIndices k T).card +
        (rightOuterCantorColBoundaryIndices k T).card := by
  classical
  unfold cantorColCrossings
  rw [topBottomCantorBoundaryIndices_succ_eq_outerBlockUnion]
  have hdisj : Disjoint (leftOuterCantorColBoundaryIndices k T)
      ((rightOuterCantorColBoundaryIndices k T).image (fun c => c + 2 * 3 ^ k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro c hcLeft hcRight
    have hcLeftCant : c ∈ cantorRows k := (Finset.mem_filter.mp hcLeft).1
    rcases Finset.mem_image.mp hcRight with ⟨s, hs, hEq⟩
    have hsCant : s ∈ cantorRows k := (Finset.mem_filter.mp hs).1
    have hclt : c < 3 ^ k := mem_cantorRows_lt k hcLeftCant
    have hslt : s < 3 ^ k := mem_cantorRows_lt k hsCant
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hinj : Function.Injective (fun c : ℕ => c + 2 * 3 ^ k) := by
    intro a b hab
    exact Nat.add_right_cancel hab
  have hcardImg :
      ((rightOuterCantorColBoundaryIndices k T).image (fun c => c + 2 * 3 ^ k)).card =
        (rightOuterCantorColBoundaryIndices k T).card := by
    simpa using
      (Finset.card_image_of_injective
        (s := rightOuterCantorColBoundaryIndices k T)
        (f := fun c : ℕ => c + 2 * 3 ^ k) hinj)
  simp [hcardImg]

theorem cantorCrossings_sum_succ_eq_outerCardSum
    (k : ℕ) (T : Finset (ℕ × ℕ)) :
    cantorRowCrossings (k + 1) T + cantorColCrossings (k + 1) T =
      (topOuterCantorRowBoundaryIndices k T).card +
        (bottomOuterCantorRowBoundaryIndices k T).card +
          (leftOuterCantorColBoundaryIndices k T).card +
            (rightOuterCantorColBoundaryIndices k T).card := by
  rw [cantorRowCrossings_succ_eq_topBottomOuterCardSum,
    cantorColCrossings_succ_eq_leftRightOuterCardSum]
  omega

theorem cantorColCrossings_singleton_topLeft_one_vs_blockSlice_sum :
    cantorColCrossings 1 ({(0, 0)} : Finset (ℕ × ℕ)) = 1 ∧
      (∑ i : Fin 8, cantorColCrossings 0 (blockSlice 0 i ({(0, 0)} : Finset (ℕ × ℕ)))) = 0 := by
  native_decide

theorem not_universal_cantorColCrossings_succ_eq_sum_blockSlice_colCrossings :
    ¬ ∀ k : ℕ, ∀ T : Finset (ℕ × ℕ),
        cantorColCrossings (k + 1) T =
          ∑ i : Fin 8, cantorColCrossings k (blockSlice k i T) := by
  intro h
  have hcontra := h 0 ({(0, 0)} : Finset (ℕ × ℕ))
  rcases cantorColCrossings_singleton_topLeft_one_vs_blockSlice_sum with ⟨hcol, hsum⟩
  rw [hcol, hsum] at hcontra
  exact Nat.one_ne_zero hcontra

theorem boundary_ge_cantorRowCrossings (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k) :
    boundarySize k T ≥ cantorRowCrossings k T := by
  simpa [cantorRowCrossings] using
    boundary_ge_card_leftRightCantorBoundaryIndices k T hT

theorem boundary_ge_cantorColCrossings (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k) :
    boundarySize k T ≥ cantorColCrossings k T := by
  simpa [cantorColCrossings] using
    boundary_ge_card_topBottomCantorBoundaryIndices k T hT

theorem exists_horizontalBoundaryEdge_on_leftRightCantorBoundaryIndex
    (k : ℕ) (T : Finset (ℕ × ℕ)) (r : ℕ)
    (hr : r ∈ leftRightCantorBoundaryIndices k T) :
    ∃ m : ℕ, (((r, m), (r, m + 1)) : ((ℕ × ℕ) × (ℕ × ℕ))) ∈ boundary k T := by
  classical
  have hrr : r ∈ cantorRows k := (Finset.mem_filter.mp hr).1
  have hneq : ((r, 0) ∈ T) ≠ ((r, 3 ^ k - 1) ∈ T) := (Finset.mem_filter.mp hr).2
  by_cases h0 : (r, 0) ∈ T
  · have hn : (r, 3 ^ k - 1) ∉ T := by
      intro hn
      exact hneq (by simp [h0, hn])
    by_cases hk0 : k = 0
    · subst hk0
      exfalso
      have : (r, 0) = (r, 3 ^ (0 : ℕ) - 1) := by simp
      simpa [this] using hn h0
    let n : ℕ := 3 ^ k - 1
    have hnlt : n < 3 ^ k := by
      have hpos : 0 < 3 ^ k := pow_pos (by norm_num : 0 < (3 : ℕ)) k
      dsimp [n]
      exact Nat.sub_lt_self (by norm_num : 0 < (1 : ℕ)) hpos
    have hn' : (r, n) ∉ T := by
      dsimp [n]
      exact hn
    have hex :
        ∃ m < n, ((r, m) ∈ T) ≠ ((r, m + 1) ∈ T) := by
      have := exists_adjacent_diff_of_mem0_not_mem_last n (fun c => (r, c) ∈ T) h0 hn'
      simpa using this
    rcases hex with ⟨m, hm, hdiff⟩
    have hcell₁ : (r, m) ∈ carpetCells k :=
      mem_carpetCells_of_mem_cantorRows k hrr (lt_trans hm hnlt)
    have hcell₂ : (r, m + 1) ∈ carpetCells k := by
      have : m + 1 < 3 ^ k := by omega
      exact mem_carpetCells_of_mem_cantorRows k hrr this
    let e : ((ℕ × ℕ) × (ℕ × ℕ)) := ((r, m), (r, m + 1))
    have hedge : e ∈ carpetEdges k := rowEdge_mem_carpetEdges k r m hcell₁ hcell₂
    have heB : e ∈ boundary k T := by
      by_cases hmIn : (r, m) ∈ T
      · have hm1Not : (r, m + 1) ∉ T := by
          intro hm1In
          exact hdiff (by simp [hmIn, hm1In])
        simp [boundary, hedge, e, hmIn, hm1Not]
      · have hm1In : (r, m + 1) ∈ T := by
          by_contra hm1Not
          exact hdiff (by simp [hmIn, hm1Not])
        simp [boundary, hedge, e, hmIn, hm1In]
    exact ⟨m, by simpa [e] using heB⟩
  · have hn : (r, 3 ^ k - 1) ∈ T := by
      by_contra hn
      exact hneq (by simp [h0, hn])
    by_cases hk0 : k = 0
    · subst hk0
      exfalso
      have : (r, 0) = (r, 3 ^ (0 : ℕ) - 1) := by simp
      simpa [this] using h0 hn
    let n : ℕ := 3 ^ k - 1
    have hnlt : n < 3 ^ k := by
      have hpos : 0 < 3 ^ k := pow_pos (by norm_num : 0 < (3 : ℕ)) k
      dsimp [n]
      exact Nat.sub_lt_self (by norm_num : 0 < (1 : ℕ)) hpos
    have hn' : (r, n) ∈ T := by
      dsimp [n]
      exact hn
    have hnNot : ¬ ((r, n) ∉ T) := by
      intro hnn
      exact hnn hn'
    have hex :
        ∃ m < n, ((r, m) ∉ T) ≠ ((r, m + 1) ∉ T) := by
      have := exists_adjacent_diff_of_mem0_not_mem_last n (fun c => (r, c) ∉ T) h0 hnNot
      simpa using this
    rcases hex with ⟨m, hm, hdiff⟩
    have hcell₁ : (r, m) ∈ carpetCells k :=
      mem_carpetCells_of_mem_cantorRows k hrr (lt_trans hm hnlt)
    have hcell₂ : (r, m + 1) ∈ carpetCells k := by
      have hm1_le : m + 1 ≤ n := Nat.succ_le_iff.2 hm
      have : m + 1 < 3 ^ k := lt_of_le_of_lt hm1_le hnlt
      exact mem_carpetCells_of_mem_cantorRows k hrr this
    let e : ((ℕ × ℕ) × (ℕ × ℕ)) := ((r, m), (r, m + 1))
    have hedge : e ∈ carpetEdges k := rowEdge_mem_carpetEdges k r m hcell₁ hcell₂
    have heB : e ∈ boundary k T := by
      by_cases hmIn : (r, m) ∈ T
      · have hm1Not : (r, m + 1) ∉ T := by
          intro hm1In
          have : ((r, m) ∉ T) = ((r, m + 1) ∉ T) := by
            simp [hmIn, hm1In]
          exact hdiff this
        simp [boundary, hedge, e, hmIn, hm1Not]
      · have hm1In : (r, m + 1) ∈ T := by
          by_contra hm1Not
          exact hdiff (by simp [hmIn, hm1Not])
        simp [boundary, hedge, e, hmIn, hm1In]
    exact ⟨m, by simpa [e] using heB⟩

theorem exists_verticalBoundaryEdge_on_topBottomCantorBoundaryIndex
    (k : ℕ) (T : Finset (ℕ × ℕ)) (c : ℕ)
    (hc : c ∈ topBottomCantorBoundaryIndices k T) :
    ∃ m : ℕ, (((m, c), (m + 1, c)) : ((ℕ × ℕ) × (ℕ × ℕ))) ∈ boundary k T := by
  classical
  have hcc : c ∈ cantorRows k := (Finset.mem_filter.mp hc).1
  have hneq : ((0, c) ∈ T) ≠ ((3 ^ k - 1, c) ∈ T) := (Finset.mem_filter.mp hc).2
  by_cases h0 : (0, c) ∈ T
  · have hn : (3 ^ k - 1, c) ∉ T := by
      intro hn
      exact hneq (by simp [h0, hn])
    by_cases hk0 : k = 0
    · subst hk0
      exfalso
      have : (0, c) = (3 ^ (0 : ℕ) - 1, c) := by simp
      simpa [this] using hn h0
    let n : ℕ := 3 ^ k - 1
    have hnlt : n < 3 ^ k := by
      have hpos : 0 < 3 ^ k := pow_pos (by norm_num : 0 < (3 : ℕ)) k
      dsimp [n]
      exact Nat.sub_lt_self (by norm_num : 0 < (1 : ℕ)) hpos
    have hn' : (n, c) ∉ T := by
      dsimp [n]
      exact hn
    have hex :
        ∃ m < n, ((m, c) ∈ T) ≠ ((m + 1, c) ∈ T) := by
      have := exists_adjacent_diff_of_mem0_not_mem_last n (fun r => (r, c) ∈ T) h0 hn'
      simpa using this
    rcases hex with ⟨m, hm, hdiff⟩
    have hcell₁ : (m, c) ∈ carpetCells k :=
      mem_carpetCells_of_mem_cantorCols k hcc (lt_trans hm hnlt)
    have hcell₂ : (m + 1, c) ∈ carpetCells k := by
      have : m + 1 < 3 ^ k := by omega
      exact mem_carpetCells_of_mem_cantorCols k hcc this
    let e : ((ℕ × ℕ) × (ℕ × ℕ)) := ((m, c), (m + 1, c))
    have hedge : e ∈ carpetEdges k := colEdge_mem_carpetEdges k m c hcell₁ hcell₂
    have heB : e ∈ boundary k T := by
      by_cases hmIn : (m, c) ∈ T
      · have hm1Not : (m + 1, c) ∉ T := by
          intro hm1In
          exact hdiff (by simp [hmIn, hm1In])
        simp [boundary, hedge, e, hmIn, hm1Not]
      · have hm1In : (m + 1, c) ∈ T := by
          by_contra hm1Not
          exact hdiff (by simp [hmIn, hm1Not])
        simp [boundary, hedge, e, hmIn, hm1In]
    exact ⟨m, by simpa [e] using heB⟩
  · have hn : (3 ^ k - 1, c) ∈ T := by
      by_contra hn
      exact hneq (by simp [h0, hn])
    by_cases hk0 : k = 0
    · subst hk0
      exfalso
      have : (0, c) = (3 ^ (0 : ℕ) - 1, c) := by simp
      simpa [this] using h0 hn
    let n : ℕ := 3 ^ k - 1
    have hnlt : n < 3 ^ k := by
      have hpos : 0 < 3 ^ k := pow_pos (by norm_num : 0 < (3 : ℕ)) k
      dsimp [n]
      exact Nat.sub_lt_self (by norm_num : 0 < (1 : ℕ)) hpos
    have hn' : (n, c) ∈ T := by
      dsimp [n]
      exact hn
    have hnNot : ¬ ((n, c) ∉ T) := by
      intro hnn
      exact hnn hn'
    have hex :
        ∃ m < n, ((m, c) ∉ T) ≠ ((m + 1, c) ∉ T) := by
      have := exists_adjacent_diff_of_mem0_not_mem_last n (fun r => (r, c) ∉ T) h0 hnNot
      simpa using this
    rcases hex with ⟨m, hm, hdiff⟩
    have hcell₁ : (m, c) ∈ carpetCells k :=
      mem_carpetCells_of_mem_cantorCols k hcc (lt_trans hm hnlt)
    have hcell₂ : (m + 1, c) ∈ carpetCells k := by
      have hm1_le : m + 1 ≤ n := Nat.succ_le_iff.2 hm
      have : m + 1 < 3 ^ k := lt_of_le_of_lt hm1_le hnlt
      exact mem_carpetCells_of_mem_cantorCols k hcc this
    let e : ((ℕ × ℕ) × (ℕ × ℕ)) := ((m, c), (m + 1, c))
    have hedge : e ∈ carpetEdges k := colEdge_mem_carpetEdges k m c hcell₁ hcell₂
    have heB : e ∈ boundary k T := by
      by_cases hmIn : (m, c) ∈ T
      · have hm1Not : (m + 1, c) ∉ T := by
          intro hm1In
          have : ((m, c) ∉ T) = ((m + 1, c) ∉ T) := by
            simp [hmIn, hm1In]
          exact hdiff this
        simp [boundary, hedge, e, hmIn, hm1Not]
      · have hm1In : (m + 1, c) ∈ T := by
          by_contra hm1Not
          exact hdiff (by simp [hmIn, hm1Not])
        simp [boundary, hedge, e, hmIn, hm1In]
    exact ⟨m, by simpa [e] using heB⟩

theorem boundary_ge_cantorCrossings_sum (k : ℕ) (T : Finset (ℕ × ℕ)) :
    boundarySize k T ≥ cantorRowCrossings k T + cantorColCrossings k T := by
  classical
  let gRow : {r // r ∈ leftRightCantorBoundaryIndices k T} → ((ℕ × ℕ) × (ℕ × ℕ)) :=
    fun rr =>
      let m := Classical.choose (exists_horizontalBoundaryEdge_on_leftRightCantorBoundaryIndex k T rr.1 rr.2)
      ((rr.1, m), (rr.1, m + 1))
  let gCol : {c // c ∈ topBottomCantorBoundaryIndices k T} → ((ℕ × ℕ) × (ℕ × ℕ)) :=
    fun cc =>
      let m := Classical.choose (exists_verticalBoundaryEdge_on_topBottomCantorBoundaryIndex k T cc.1 cc.2)
      ((m, cc.1), (m + 1, cc.1))
  have hgRow_mem :
      ∀ rr : {r // r ∈ leftRightCantorBoundaryIndices k T}, gRow rr ∈ boundary k T := by
    intro rr
    simpa [gRow] using
      (Classical.choose_spec (exists_horizontalBoundaryEdge_on_leftRightCantorBoundaryIndex k T rr.1 rr.2))
  have hgCol_mem :
      ∀ cc : {c // c ∈ topBottomCantorBoundaryIndices k T}, gCol cc ∈ boundary k T := by
    intro cc
    simpa [gCol] using
      (Classical.choose_spec (exists_verticalBoundaryEdge_on_topBottomCantorBoundaryIndex k T cc.1 cc.2))
  have hgRow_inj : Function.Injective gRow := by
    intro a b hab
    apply Subtype.ext
    exact by
      simpa [gRow] using congrArg (fun e => e.1.1) hab
  have hgCol_inj : Function.Injective gCol := by
    intro a b hab
    apply Subtype.ext
    exact by
      simpa [gCol] using congrArg (fun e => e.1.2) hab
  let ERow : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (leftRightCantorBoundaryIndices k T).attach.image gRow
  let ECol : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (topBottomCantorBoundaryIndices k T).attach.image gCol
  have hERow_sub : ERow ⊆ boundary k T := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨rr, hrr, rfl⟩
    exact hgRow_mem rr
  have hECol_sub : ECol ⊆ boundary k T := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨cc, hcc, rfl⟩
    exact hgCol_mem cc
  have hdisj : Disjoint ERow ECol := by
    refine Finset.disjoint_left.mpr ?_
    intro e heR heC
    rcases Finset.mem_image.mp heR with ⟨rr, hrr, rfl⟩
    rcases Finset.mem_image.mp heC with ⟨cc, hcc, hEq⟩
    have h1 :
        (Classical.choose (exists_verticalBoundaryEdge_on_topBottomCantorBoundaryIndex k T cc.1 cc.2)) = rr.1 := by
      simpa [gRow, gCol] using congrArg (fun e => e.1.1) hEq
    have h2 :
        (Classical.choose (exists_verticalBoundaryEdge_on_topBottomCantorBoundaryIndex k T cc.1 cc.2)) + 1 = rr.1 := by
      simpa [gRow, gCol] using congrArg (fun e => e.2.1) hEq
    omega
  have hsub : ERow ∪ ECol ⊆ boundary k T := by
    intro e he
    rcases Finset.mem_union.mp he with heR | heC
    · exact hERow_sub heR
    · exact hECol_sub heC
  have hcardRow : ERow.card = (leftRightCantorBoundaryIndices k T).card := by
    simpa [ERow] using
      (Finset.card_image_of_injective (s := (leftRightCantorBoundaryIndices k T).attach) (f := gRow) hgRow_inj)
  have hcardCol : ECol.card = (topBottomCantorBoundaryIndices k T).card := by
    simpa [ECol] using
      (Finset.card_image_of_injective (s := (topBottomCantorBoundaryIndices k T).attach) (f := gCol) hgCol_inj)
  have hcardUnion : (ERow ∪ ECol).card = ERow.card + ECol.card := by
    have hinter0 : (ERow ∩ ECol).card = 0 := by
      simpa [Finset.card_eq_zero] using (Finset.disjoint_iff_inter_eq_empty.mp hdisj)
    have hcard := Finset.card_union_add_card_inter ERow ECol
    have hcard' : (ERow ∪ ECol).card + 0 = ERow.card + ECol.card := by
      simpa [hinter0] using hcard
    simpa using hcard'
  have hle : (leftRightCantorBoundaryIndices k T).card + (topBottomCantorBoundaryIndices k T).card ≤
      (boundary k T).card := by
    calc
      (leftRightCantorBoundaryIndices k T).card + (topBottomCantorBoundaryIndices k T).card
          = ERow.card + ECol.card := by rw [hcardRow, hcardCol]
      _ = (ERow ∪ ECol).card := by rw [hcardUnion]
      _ ≤ (boundary k T).card := Finset.card_le_card hsub
  simpa [cantorRowCrossings, cantorColCrossings, boundarySize] using hle

theorem boundary_ge_cuberoot_of_cantorCrossings_sum
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hsum : ((cantorRowCrossings k T + cantorColCrossings k T : ℕ) : ℝ) ≥
      (T.card : ℝ) ^ (1/3 : ℝ)) :
    (boundarySize k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) := by
  have hbdNat : boundarySize k T ≥ cantorRowCrossings k T + cantorColCrossings k T :=
    boundary_ge_cantorCrossings_sum k T
  have hbd : (boundarySize k T : ℝ) ≥
      ((cantorRowCrossings k T + cantorColCrossings k T : ℕ) : ℝ) := by
    exact_mod_cast hbdNat
  linarith

theorem leftRightCantorSeparator_of_leftRightSeparator
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hsep : leftRightSeparator k T) :
    leftRightCantorSeparator k T := by
  refine ⟨?_, ?_⟩
  · intro r hr
    exact hsep.1 r (mem_cantorRows_lt k hr)
  · intro r hr
    exact hsep.2 r (mem_cantorRows_lt k hr)

theorem topBottomCantorSeparator_of_topBottomSeparator
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hsep : topBottomSeparator k T) :
    topBottomCantorSeparator k T := by
  refine ⟨?_, ?_⟩
  · intro c hc
    exact hsep.1 c (mem_cantorRows_lt k hc)
  · intro c hc
    exact hsep.2 c (mem_cantorRows_lt k hc)

theorem cantorRowCrossings_eq_two_pow_of_leftRightCantorSeparator
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hsep : leftRightCantorSeparator k T) :
    cantorRowCrossings k T = 2 ^ k := by
  unfold cantorRowCrossings
  have hEq : leftRightCantorBoundaryIndices k T = cantorRows k := by
    apply Finset.ext
    intro r
    by_cases hr : r ∈ cantorRows k
    · have hL : (r, 0) ∈ T := hsep.1 r hr
      have hR : (r, 3 ^ k - 1) ∉ T := hsep.2 r hr
      simp [leftRightCantorBoundaryIndices, hr, hL, hR]
    · simp [leftRightCantorBoundaryIndices, hr]
  simpa [hEq] using cantorRows_card k

theorem cantorColCrossings_eq_two_pow_of_topBottomCantorSeparator
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hsep : topBottomCantorSeparator k T) :
    cantorColCrossings k T = 2 ^ k := by
  unfold cantorColCrossings
  have hEq : topBottomCantorBoundaryIndices k T = cantorRows k := by
    apply Finset.ext
    intro c
    by_cases hc : c ∈ cantorRows k
    · have hTop : (0, c) ∈ T := hsep.1 c hc
      have hBot : (3 ^ k - 1, c) ∉ T := hsep.2 c hc
      simp [topBottomCantorBoundaryIndices, hc, hTop, hBot]
    · simp [topBottomCantorBoundaryIndices, hc]
  simpa [hEq] using cantorRows_card k

theorem cantorRowCrossings_eq_two_pow_of_leftRightSeparator
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hsep : leftRightSeparator k T) :
    cantorRowCrossings k T = 2 ^ k := by
  exact cantorRowCrossings_eq_two_pow_of_leftRightCantorSeparator k T
    (leftRightCantorSeparator_of_leftRightSeparator k T hsep)

theorem cantorColCrossings_eq_two_pow_of_topBottomSeparator
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hsep : topBottomSeparator k T) :
    cantorColCrossings k T = 2 ^ k := by
  exact cantorColCrossings_eq_two_pow_of_topBottomCantorSeparator k T
    (topBottomCantorSeparator_of_topBottomSeparator k T hsep)

theorem cantorRowCrossings_ge_cuberoot_of_leftRightCantorSeparator
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k)
    (hsep : leftRightCantorSeparator k T) :
    (cantorRowCrossings k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) := by
  have hcount : (cantorRowCrossings k T : ℝ) = (2 ^ k : ℝ) := by
    exact_mod_cast cantorRowCrossings_eq_two_pow_of_leftRightCantorSeparator k T hsep
  have hcard_le : (T.card : ℝ) ≤ (8 ^ k : ℝ) := by
    have hcard_nat : T.card ≤ (carpetCells k).card := Finset.card_le_card hT
    simpa [carpetCells_card k] using
      (show (T.card : ℝ) ≤ ((carpetCells k).card : ℝ) from by
        exact_mod_cast hcard_nat)
  have hroot_le :
      (T.card : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ k : ℝ) := by
    have hmono :
        (T.card : ℝ) ^ (1/3 : ℝ) ≤ (8 ^ k : ℝ) ^ (1/3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcard_le (by positivity)
    have h8 : (8 ^ k : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ k : ℝ) :=
      eight_pow_rpow_one_third_le_two_pow k
    exact le_trans hmono h8
  linarith

theorem cantorRowCrossings_ge_cuberoot_of_leftRightSeparator
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k)
    (hsep : leftRightSeparator k T) :
    (cantorRowCrossings k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) := by
  exact cantorRowCrossings_ge_cuberoot_of_leftRightCantorSeparator k T hT
    (leftRightCantorSeparator_of_leftRightSeparator k T hsep)

theorem cantorColCrossings_ge_cuberoot_of_topBottomSeparator
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k)
    (hsep : topBottomSeparator k T) :
    (cantorColCrossings k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) := by
  have hcount : (cantorColCrossings k T : ℝ) = (2 ^ k : ℝ) := by
    exact_mod_cast cantorColCrossings_eq_two_pow_of_topBottomSeparator k T hsep
  have hcard_le : (T.card : ℝ) ≤ (8 ^ k : ℝ) := by
    have hcard_nat : T.card ≤ (carpetCells k).card := Finset.card_le_card hT
    simpa [carpetCells_card k] using
      (show (T.card : ℝ) ≤ ((carpetCells k).card : ℝ) from by
        exact_mod_cast hcard_nat)
  have hroot_le :
      (T.card : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ k : ℝ) := by
    have hmono :
        (T.card : ℝ) ^ (1/3 : ℝ) ≤ (8 ^ k : ℝ) ^ (1/3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcard_le (by positivity)
    have h8 : (8 ^ k : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ k : ℝ) :=
      eight_pow_rpow_one_third_le_two_pow k
    exact le_trans hmono h8
  linarith

theorem cantorColCrossings_ge_cuberoot_of_topBottomCantorSeparator
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k)
    (hsep : topBottomCantorSeparator k T) :
    (cantorColCrossings k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) := by
  have hcount : (cantorColCrossings k T : ℝ) = (2 ^ k : ℝ) := by
    exact_mod_cast cantorColCrossings_eq_two_pow_of_topBottomCantorSeparator k T hsep
  have hcard_le : (T.card : ℝ) ≤ (8 ^ k : ℝ) := by
    have hcard_nat : T.card ≤ (carpetCells k).card := Finset.card_le_card hT
    simpa [carpetCells_card k] using
      (show (T.card : ℝ) ≤ ((carpetCells k).card : ℝ) from by
        exact_mod_cast hcard_nat)
  have hroot_le :
      (T.card : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ k : ℝ) := by
    have hmono :
        (T.card : ℝ) ^ (1/3 : ℝ) ≤ (8 ^ k : ℝ) ^ (1/3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcard_le (by positivity)
    have h8 : (8 ^ k : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ k : ℝ) :=
      eight_pow_rpow_one_third_le_two_pow k
    exact le_trans hmono h8
  linarith

theorem boundary_ge_cuberoot_of_leftRightCantorSeparator
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k)
    (hsep : leftRightCantorSeparator k T) :
    (boundarySize k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) := by
  have hbd : (boundarySize k T : ℝ) ≥ (cantorRowCrossings k T : ℝ) := by
    exact_mod_cast boundary_ge_cantorRowCrossings k T hT
  have hrow : (cantorRowCrossings k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) :=
    cantorRowCrossings_ge_cuberoot_of_leftRightCantorSeparator k T hT hsep
  linarith

theorem boundary_ge_cuberoot_of_topBottomCantorSeparator
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k)
    (hsep : topBottomCantorSeparator k T) :
    (boundarySize k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) := by
  have hbd : (boundarySize k T : ℝ) ≥ (cantorColCrossings k T : ℝ) := by
    exact_mod_cast boundary_ge_cantorColCrossings k T hT
  have hcol : (cantorColCrossings k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) :=
    cantorColCrossings_ge_cuberoot_of_topBottomCantorSeparator k T hT hsep
  linarith

theorem boundary_ge_cuberoot_of_leftRightSeparator_via_cantorCrossings
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k)
    (hsep : leftRightSeparator k T) :
    (boundarySize k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) := by
  have hbd : (boundarySize k T : ℝ) ≥ (cantorRowCrossings k T : ℝ) := by
    exact_mod_cast boundary_ge_cantorRowCrossings k T hT
  have hrow : (cantorRowCrossings k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) :=
    cantorRowCrossings_ge_cuberoot_of_leftRightSeparator k T hT hsep
  linarith

theorem boundary_ge_cuberoot_of_topBottomSeparator_via_cantorCrossings
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k)
    (hsep : topBottomSeparator k T) :
    (boundarySize k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) := by
  have hbd : (boundarySize k T : ℝ) ≥ (cantorColCrossings k T : ℝ) := by
    exact_mod_cast boundary_ge_cantorColCrossings k T hT
  have hcol : (cantorColCrossings k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) :=
    cantorColCrossings_ge_cuberoot_of_topBottomSeparator k T hT hsep
  linarith

theorem cantorCrossings_sum_ge_cuberoot_of_leftRightCantorSeparator
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k)
    (hsep : leftRightCantorSeparator k T) :
    ((cantorRowCrossings k T + cantorColCrossings k T : ℕ) : ℝ) ≥
      (T.card : ℝ) ^ (1/3 : ℝ) := by
  have hrow : (cantorRowCrossings k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) :=
    cantorRowCrossings_ge_cuberoot_of_leftRightCantorSeparator k T hT hsep
  have hsum_ge :
      ((cantorRowCrossings k T + cantorColCrossings k T : ℕ) : ℝ) ≥
        (cantorRowCrossings k T : ℝ) := by
    have hnat : cantorRowCrossings k T ≤ cantorRowCrossings k T + cantorColCrossings k T :=
      Nat.le_add_right _ _
    exact_mod_cast hnat
  linarith

theorem cantorCrossings_sum_ge_cuberoot_of_topBottomCantorSeparator
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k)
    (hsep : topBottomCantorSeparator k T) :
    ((cantorRowCrossings k T + cantorColCrossings k T : ℕ) : ℝ) ≥
      (T.card : ℝ) ^ (1/3 : ℝ) := by
  have hcol : (cantorColCrossings k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) :=
    cantorColCrossings_ge_cuberoot_of_topBottomCantorSeparator k T hT hsep
  have hsum_ge :
      ((cantorRowCrossings k T + cantorColCrossings k T : ℕ) : ℝ) ≥
        (cantorColCrossings k T : ℝ) := by
    have hnat : cantorColCrossings k T ≤ cantorRowCrossings k T + cantorColCrossings k T :=
      Nat.le_add_left _ _
    exact_mod_cast hnat
  linarith

theorem cantorCrossings_sum_eq_two_pow_succ_of_bidirectionalCantorSeparators
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hLR : leftRightCantorSeparator k T)
    (hTB : topBottomCantorSeparator k T) :
    cantorRowCrossings k T + cantorColCrossings k T = 2 ^ (k + 1) := by
  have hrow : cantorRowCrossings k T = 2 ^ k :=
    cantorRowCrossings_eq_two_pow_of_leftRightCantorSeparator k T hLR
  have hcol : cantorColCrossings k T = 2 ^ k :=
    cantorColCrossings_eq_two_pow_of_topBottomCantorSeparator k T hTB
  rw [hrow, hcol]
  calc
    2 ^ k + 2 ^ k = 2 * 2 ^ k := by omega
    _ = 2 ^ (k + 1) := by simp [pow_succ, Nat.mul_comm]

theorem cantorCrossings_sum_ge_two_mul_cuberoot_of_bidirectionalCantorSeparators
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k)
    (hLR : leftRightCantorSeparator k T)
    (hTB : topBottomCantorSeparator k T) :
    ((cantorRowCrossings k T + cantorColCrossings k T : ℕ) : ℝ) ≥
      2 * (T.card : ℝ) ^ (1/3 : ℝ) := by
  have hsum : ((cantorRowCrossings k T + cantorColCrossings k T : ℕ) : ℝ) = (2 ^ (k + 1) : ℝ) := by
    exact_mod_cast cantorCrossings_sum_eq_two_pow_succ_of_bidirectionalCantorSeparators k T hLR hTB
  have hcard_le : (T.card : ℝ) ≤ (8 ^ k : ℝ) := by
    have hcard_nat : T.card ≤ (carpetCells k).card := Finset.card_le_card hT
    simpa [carpetCells_card k] using
      (show (T.card : ℝ) ≤ ((carpetCells k).card : ℝ) from by
        exact_mod_cast hcard_nat)
  have hroot_le :
      (T.card : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ k : ℝ) := by
    have hmono :
        (T.card : ℝ) ^ (1/3 : ℝ) ≤ (8 ^ k : ℝ) ^ (1/3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcard_le (by positivity)
    have h8 : (8 ^ k : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ k : ℝ) :=
      eight_pow_rpow_one_third_le_two_pow k
    exact le_trans hmono h8
  have htwo : (2 : ℝ) * (T.card : ℝ) ^ (1/3 : ℝ) ≤ (2 : ℝ) * (2 ^ k : ℝ) := by
    exact mul_le_mul_of_nonneg_left hroot_le (by positivity)
  have hpow : (2 : ℝ) * (2 ^ k : ℝ) = (2 ^ (k + 1) : ℝ) := by
    simp [pow_succ, mul_comm]
  linarith

theorem boundary_ge_two_pow_of_leftRightCantorSeparator_via_cantorCrossings
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k)
    (hsep : leftRightCantorSeparator k T) :
    boundarySize k T ≥ 2 ^ k := by
  have hbd : boundarySize k T ≥ cantorRowCrossings k T :=
    boundary_ge_cantorRowCrossings k T hT
  rw [cantorRowCrossings_eq_two_pow_of_leftRightCantorSeparator k T hsep] at hbd
  exact hbd

theorem boundary_ge_two_pow_of_topBottomCantorSeparator_via_cantorCrossings
    (k : ℕ) (T : Finset (ℕ × ℕ))
    (hT : T ⊆ carpetCells k)
    (hsep : topBottomCantorSeparator k T) :
    boundarySize k T ≥ 2 ^ k := by
  have hbd : boundarySize k T ≥ cantorColCrossings k T :=
    boundary_ge_cantorColCrossings k T hT
  rw [cantorColCrossings_eq_two_pow_of_topBottomCantorSeparator k T hsep] at hbd
  exact hbd

theorem compensation_ge_two_mul_cantorRowCrossings_of_recursiveZeroCrossProfile
    (k : ℕ) (hk : k ≥ 1)
    (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S) :
    (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
      ((crossBoundaryEdges k S).card : ℝ) ≥ 2 * (cantorRowCrossings k T : ℝ) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 1) hk)
  rcases hprof with ⟨h0, h1, h2, h3, h4, h5, h6, h7, hcross⟩
  have hTsubSlice : blockSlice k halfOccIdx3 S ⊆ carpetCells k :=
    blockSlice_subset k halfOccIdx3 S hS
  have hTsub : T ⊆ carpetCells k := by
    simpa [h3] using hTsubSlice
  have hsumNat : (∑ i : Fin 8, boundarySize k (blockSlice k i S)) = 2 * boundarySize k T :=
    recursiveZeroCrossProfile_internal_boundary_sum k T S hk0
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, hcross⟩
  have hsumR :
      (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) = (2 * boundarySize k T : ℝ) := by
    exact_mod_cast hsumNat
  have hcrossR : ((crossBoundaryEdges k S).card : ℝ) = 0 := by
    exact_mod_cast hcross
  have hbd : (boundarySize k T : ℝ) ≥ (cantorRowCrossings k T : ℝ) := by
    exact_mod_cast boundary_ge_cantorRowCrossings k T hTsub
  have hdouble : (2 * boundarySize k T : ℝ) ≥ 2 * (cantorRowCrossings k T : ℝ) := by
    nlinarith
  calc
    (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
        ((crossBoundaryEdges k S).card : ℝ)
        = (2 * boundarySize k T : ℝ) := by simp [hsumR, hcrossR]
    _ ≥ 2 * (cantorRowCrossings k T : ℝ) := hdouble

theorem compensation_ge_two_mul_cantorColCrossings_of_recursiveZeroCrossProfile
    (k : ℕ) (hk : k ≥ 1)
    (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S) :
    (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
      ((crossBoundaryEdges k S).card : ℝ) ≥ 2 * (cantorColCrossings k T : ℝ) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 1) hk)
  rcases hprof with ⟨h0, h1, h2, h3, h4, h5, h6, h7, hcross⟩
  have hTsubSlice : blockSlice k halfOccIdx3 S ⊆ carpetCells k :=
    blockSlice_subset k halfOccIdx3 S hS
  have hTsub : T ⊆ carpetCells k := by
    simpa [h3] using hTsubSlice
  have hsumNat : (∑ i : Fin 8, boundarySize k (blockSlice k i S)) = 2 * boundarySize k T :=
    recursiveZeroCrossProfile_internal_boundary_sum k T S hk0
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, hcross⟩
  have hsumR :
      (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) = (2 * boundarySize k T : ℝ) := by
    exact_mod_cast hsumNat
  have hcrossR : ((crossBoundaryEdges k S).card : ℝ) = 0 := by
    exact_mod_cast hcross
  have hbd : (boundarySize k T : ℝ) ≥ (cantorColCrossings k T : ℝ) := by
    exact_mod_cast boundary_ge_cantorColCrossings k T hTsub
  have hdouble : (2 * boundarySize k T : ℝ) ≥ 2 * (cantorColCrossings k T : ℝ) := by
    nlinarith
  calc
    (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
        ((crossBoundaryEdges k S).card : ℝ)
        = (2 * boundarySize k T : ℝ) := by simp [hsumR, hcrossR]
    _ ≥ 2 * (cantorColCrossings k T : ℝ) := hdouble

theorem compensation_ge_two_pow_succ_of_recursiveZeroCrossProfile_leftRightSeparator_via_cantorCrossings
    (k : ℕ) (hk : k ≥ 1)
    (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S)
    (hsep : leftRightSeparator k T) :
    (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
      ((crossBoundaryEdges k S).card : ℝ) ≥ (2 ^ (k + 1) : ℝ) := by
  have hcomp :
      (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
        ((crossBoundaryEdges k S).card : ℝ) ≥ 2 * (cantorRowCrossings k T : ℝ) :=
    compensation_ge_two_mul_cantorRowCrossings_of_recursiveZeroCrossProfile k hk T S hS hprof
  have hcrossEq : (cantorRowCrossings k T : ℝ) = (2 ^ k : ℝ) := by
    exact_mod_cast cantorRowCrossings_eq_two_pow_of_leftRightSeparator k T hsep
  calc
    (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
        ((crossBoundaryEdges k S).card : ℝ)
        ≥ 2 * (cantorRowCrossings k T : ℝ) := hcomp
    _ = 2 * (2 ^ k : ℝ) := by rw [hcrossEq]
    _ = (2 ^ (k + 1) : ℝ) := by simp [pow_succ, mul_comm]

theorem compensation_ge_two_pow_succ_of_recursiveZeroCrossProfile_topBottomSeparator_via_cantorCrossings
    (k : ℕ) (hk : k ≥ 1)
    (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S)
    (hsep : topBottomSeparator k T) :
    (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
      ((crossBoundaryEdges k S).card : ℝ) ≥ (2 ^ (k + 1) : ℝ) := by
  have hcomp :
      (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
        ((crossBoundaryEdges k S).card : ℝ) ≥ 2 * (cantorColCrossings k T : ℝ) :=
    compensation_ge_two_mul_cantorColCrossings_of_recursiveZeroCrossProfile k hk T S hS hprof
  have hcrossEq : (cantorColCrossings k T : ℝ) = (2 ^ k : ℝ) := by
    exact_mod_cast cantorColCrossings_eq_two_pow_of_topBottomSeparator k T hsep
  calc
    (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
        ((crossBoundaryEdges k S).card : ℝ)
        ≥ 2 * (cantorColCrossings k T : ℝ) := hcomp
    _ = 2 * (2 ^ k : ℝ) := by rw [hcrossEq]
    _ = (2 ^ (k + 1) : ℝ) := by simp [pow_succ, mul_comm]

theorem card_eq_three_mul_carpetCells_add_two_mul_of_recursiveZeroCrossProfile
    (k : ℕ) (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S) :
    S.card = 3 * (carpetCells k).card + 2 * T.card := by
  rcases hprof with ⟨h0, h1, h2, h3, h4, h5, h6, h7, _hcross⟩
  have hcard : S.card = ∑ i : Fin 8, (blockSlice k i S).card :=
    card_eq_sum_blockSlice k S hS
  have hsum :
      (∑ i : Fin 8, (blockSlice k i S).card) =
        (blockSlice k halfOccIdx0 S).card +
          (blockSlice k halfOccIdx1 S).card +
            (blockSlice k halfOccIdx2 S).card +
              (blockSlice k halfOccIdx3 S).card +
                (blockSlice k halfOccIdx4 S).card +
                  (blockSlice k halfOccIdx5 S).card +
                    (blockSlice k halfOccIdx6 S).card +
                      (blockSlice k halfOccIdx7 S).card := by
    simpa [halfOccIdx0, halfOccIdx1, halfOccIdx2, halfOccIdx3,
      halfOccIdx4, halfOccIdx5, halfOccIdx6, halfOccIdx7] using
      (Fin.sum_univ_eight (fun i : Fin 8 => (blockSlice k i S).card))
  calc
    S.card = ∑ i : Fin 8, (blockSlice k i S).card := hcard
    _ = (blockSlice k halfOccIdx0 S).card +
          (blockSlice k halfOccIdx1 S).card +
            (blockSlice k halfOccIdx2 S).card +
              (blockSlice k halfOccIdx3 S).card +
                (blockSlice k halfOccIdx4 S).card +
                  (blockSlice k halfOccIdx5 S).card +
                    (blockSlice k halfOccIdx6 S).card +
                      (blockSlice k halfOccIdx7 S).card := hsum
    _ = (carpetCells k).card + (carpetCells k).card + (carpetCells k).card + T.card + T.card + 0 + 0 + 0 := by
          simp [h0, h1, h2, h3, h4, h5, h6, h7]
    _ = 3 * (carpetCells k).card + 2 * T.card := by omega

theorem two_mul_card_le_carpetCells_of_half_of_recursiveZeroCrossProfile
    (k : ℕ) (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S)
    (hhalf : 2 * S.card ≤ (carpetCells (k + 1)).card) :
    2 * T.card ≤ (carpetCells k).card := by
  have hcard : S.card = 3 * (carpetCells k).card + 2 * T.card :=
    card_eq_three_mul_carpetCells_add_two_mul_of_recursiveZeroCrossProfile k T S hS hprof
  have hhalf' : 2 * (3 * 8 ^ k + 2 * T.card) ≤ 8 ^ (k + 1) := by
    simpa [hcard, carpetCells_card] using hhalf
  have hpow : 8 ^ (k + 1) = 8 * 8 ^ k := by
    simp [pow_succ, Nat.mul_comm]
  have hhalf'' : 2 * (3 * 8 ^ k + 2 * T.card) ≤ 8 * 8 ^ k := by
    simpa [hpow] using hhalf'
  rw [carpetCells_card]
  have hhalfNat := hhalf''
  omega

theorem compensation_ge_two_mul_cuberoot_of_recursiveZeroCrossProfile_leftRightSeparator
    (k : ℕ) (hk : k ≥ 1)
    (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S)
    (hsep : leftRightSeparator k T) :
    (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
      ((crossBoundaryEdges k S).card : ℝ) ≥ 2 * (T.card : ℝ) ^ (1/3 : ℝ) := by
  rcases hprof with ⟨h0, h1, h2, h3, h4, h5, h6, h7, hcross⟩
  have hTsubSlice : blockSlice k halfOccIdx3 S ⊆ carpetCells k :=
    blockSlice_subset k halfOccIdx3 S hS
  have hTsub : T ⊆ carpetCells k := by
    simpa [h3] using hTsubSlice
  have hcomp :
      (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
        ((crossBoundaryEdges k S).card : ℝ) ≥ 2 * (cantorRowCrossings k T : ℝ) :=
    compensation_ge_two_mul_cantorRowCrossings_of_recursiveZeroCrossProfile k hk T S hS
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, hcross⟩
  have hrow : (cantorRowCrossings k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) :=
    cantorRowCrossings_ge_cuberoot_of_leftRightSeparator k T hTsub hsep
  have hdouble : 2 * (cantorRowCrossings k T : ℝ) ≥ 2 * (T.card : ℝ) ^ (1/3 : ℝ) := by
    exact mul_le_mul_of_nonneg_left hrow (by positivity)
  linarith

theorem compensation_ge_two_mul_cuberoot_of_recursiveZeroCrossProfile_topBottomSeparator
    (k : ℕ) (hk : k ≥ 1)
    (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S)
    (hsep : topBottomSeparator k T) :
    (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
      ((crossBoundaryEdges k S).card : ℝ) ≥ 2 * (T.card : ℝ) ^ (1/3 : ℝ) := by
  rcases hprof with ⟨h0, h1, h2, h3, h4, h5, h6, h7, hcross⟩
  have hTsubSlice : blockSlice k halfOccIdx3 S ⊆ carpetCells k :=
    blockSlice_subset k halfOccIdx3 S hS
  have hTsub : T ⊆ carpetCells k := by
    simpa [h3] using hTsubSlice
  have hcomp :
      (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
        ((crossBoundaryEdges k S).card : ℝ) ≥ 2 * (cantorColCrossings k T : ℝ) :=
    compensation_ge_two_mul_cantorColCrossings_of_recursiveZeroCrossProfile k hk T S hS
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, hcross⟩
  have hcol : (cantorColCrossings k T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) :=
    cantorColCrossings_ge_cuberoot_of_topBottomSeparator k T hTsub hsep
  have hdouble : 2 * (cantorColCrossings k T : ℝ) ≥ 2 * (T.card : ℝ) ^ (1/3 : ℝ) := by
    exact mul_le_mul_of_nonneg_left hcol (by positivity)
  linarith

theorem two_mul_cuberoot_le_cuberoot_of_card_of_recursiveZeroCrossProfile
    (k : ℕ) (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S)
    (hhalf : 2 * S.card ≤ (carpetCells (k + 1)).card) :
    2 * (T.card : ℝ) ^ (1/3 : ℝ) ≤ (S.card : ℝ) ^ (1/3 : ℝ) := by
  have hThalf : 2 * T.card ≤ (carpetCells k).card :=
    two_mul_card_le_carpetCells_of_half_of_recursiveZeroCrossProfile k T S hS hprof hhalf
  have hcard : S.card = 3 * (carpetCells k).card + 2 * T.card :=
    card_eq_three_mul_carpetCells_add_two_mul_of_recursiveZeroCrossProfile k T S hS hprof
  have hThalf' : 2 * T.card ≤ 8 ^ k := by
    simpa [carpetCells_card] using hThalf
  have hnat : 8 * T.card ≤ S.card := by
    rw [hcard, carpetCells_card]
    omega
  have hreal : (8 * T.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hnat
  have hroot_le : (8 * T.card : ℝ) ^ (1/3 : ℝ) ≤ (S.card : ℝ) ^ (1/3 : ℝ) := by
    exact Real.rpow_le_rpow (by positivity) hreal (by positivity)
  have htwo : (((2 : ℝ) ^ (3 : ℕ)) ^ (1/3 : ℝ)) = (2 : ℝ) := by
    calc
      (((2 : ℝ) ^ (3 : ℕ)) ^ (1/3 : ℝ))
          = (((2 : ℝ) ^ (3 : ℝ)) ^ (1/3 : ℝ)) := by
              congr 1
              symm
              exact Real.rpow_natCast (2 : ℝ) 3
      _ = (2 : ℝ) ^ ((3 : ℝ) * (1/3 : ℝ)) := by
            rw [Real.rpow_mul (by positivity)]
      _ = (2 : ℝ) := by
            norm_num
  have hleft : (8 * T.card : ℝ) ^ (1/3 : ℝ) = 2 * (T.card : ℝ) ^ (1/3 : ℝ) := by
    calc
      (8 * T.card : ℝ) ^ (1/3 : ℝ)
          = ((((2 : ℝ) ^ (3 : ℕ)) * (T.card : ℝ)) ^ (1/3 : ℝ)) := by norm_num
      _ = (((2 : ℝ) ^ (3 : ℕ)) ^ (1/3 : ℝ)) * (T.card : ℝ) ^ (1/3 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = 2 * (T.card : ℝ) ^ (1/3 : ℝ) := by
            rw [htwo]
  calc
    2 * (T.card : ℝ) ^ (1/3 : ℝ) = (8 * T.card : ℝ) ^ (1/3 : ℝ) := hleft.symm
    _ ≤ (S.card : ℝ) ^ (1/3 : ℝ) := hroot_le

theorem crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_leftRightSeparator_via_cantorCut
    (k : ℕ) (hk : k ≥ 1)
    (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S)
    (_hhalf : 2 * S.card ≤ (carpetCells (k + 1)).card)
    (hsep : leftRightSeparator k T) :
    CrossBoundaryCompensationTarget k S := by
  have hsumGe :
      (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
        ((crossBoundaryEdges k S).card : ℝ) ≥ (2 ^ (k + 1) : ℝ) :=
    compensation_ge_two_pow_succ_of_recursiveZeroCrossProfile_leftRightSeparator_via_cantorCrossings
      k hk T S hS hprof hsep
  have hcard_le : (S.card : ℝ) ≤ (8 ^ (k + 1) : ℝ) := by
    have hn : S.card ≤ (carpetCells (k + 1)).card := Finset.card_le_card hS
    simpa [carpetCells_card] using
      (show (S.card : ℝ) ≤ ((carpetCells (k + 1)).card : ℝ) from by exact_mod_cast hn)
  have hroot_le :
      (S.card : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ (k + 1) : ℝ) := by
    have hmono :
        (S.card : ℝ) ^ (1/3 : ℝ) ≤ (8 ^ (k + 1) : ℝ) ^ (1/3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcard_le (by positivity)
    have h8 : (8 ^ (k + 1) : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ (k + 1) : ℝ) :=
      eight_pow_rpow_one_third_le_two_pow (k + 1)
    exact le_trans hmono h8
  calc
    (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
        ((crossBoundaryEdges k S).card : ℝ)
        ≥ (2 ^ (k + 1) : ℝ) := hsumGe
    _ ≥ (S.card : ℝ) ^ (1/3 : ℝ) := hroot_le

theorem crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_topBottomSeparator_via_cantorCut
    (k : ℕ) (hk : k ≥ 1)
    (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S)
    (_hhalf : 2 * S.card ≤ (carpetCells (k + 1)).card)
    (hsep : topBottomSeparator k T) :
    CrossBoundaryCompensationTarget k S := by
  have hsumGe :
      (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
        ((crossBoundaryEdges k S).card : ℝ) ≥ (2 ^ (k + 1) : ℝ) :=
    compensation_ge_two_pow_succ_of_recursiveZeroCrossProfile_topBottomSeparator_via_cantorCrossings
      k hk T S hS hprof hsep
  have hcard_le : (S.card : ℝ) ≤ (8 ^ (k + 1) : ℝ) := by
    have hn : S.card ≤ (carpetCells (k + 1)).card := Finset.card_le_card hS
    simpa [carpetCells_card] using
      (show (S.card : ℝ) ≤ ((carpetCells (k + 1)).card : ℝ) from by exact_mod_cast hn)
  have hroot_le :
      (S.card : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ (k + 1) : ℝ) := by
    have hmono :
        (S.card : ℝ) ^ (1/3 : ℝ) ≤ (8 ^ (k + 1) : ℝ) ^ (1/3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcard_le (by positivity)
    have h8 : (8 ^ (k + 1) : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ (k + 1) : ℝ) :=
      eight_pow_rpow_one_third_le_two_pow (k + 1)
    exact le_trans hmono h8
  calc
    (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
        ((crossBoundaryEdges k S).card : ℝ)
        ≥ (2 ^ (k + 1) : ℝ) := hsumGe
    _ ≥ (S.card : ℝ) ^ (1/3 : ℝ) := hroot_le

theorem crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_cantorSeparator
    (k : ℕ) (hk : k ≥ 1)
    (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S)
    (hsep : topBottomCantorSeparator k T ∨ leftRightCantorSeparator k T) :
    CrossBoundaryCompensationTarget k S := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 1) hk)
  rcases hprof with ⟨h0, h1, h2, h3, h4, h5, h6, h7, hcross⟩
  have hTsubSlice : blockSlice k halfOccIdx3 S ⊆ carpetCells k :=
    blockSlice_subset k halfOccIdx3 S hS
  have hTsub : T ⊆ carpetCells k := by
    simpa [h3] using hTsubSlice
  have hbdT : boundarySize k T ≥ 2 ^ k := by
    rcases hsep with htb | hlr
    · exact boundary_ge_two_pow_of_topBottomCantorSeparator_via_cantorCrossings k T hTsub htb
    · exact boundary_ge_two_pow_of_leftRightCantorSeparator_via_cantorCrossings k T hTsub hlr
  have hsumNat : (∑ i : Fin 8, boundarySize k (blockSlice k i S)) = 2 * boundarySize k T :=
    recursiveZeroCrossProfile_internal_boundary_sum k T S hk0
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, hcross⟩
  have hsumGeTwoPowNat : 2 * boundarySize k T ≥ 2 ^ (k + 1) := by
    calc
      2 * boundarySize k T ≥ 2 * (2 ^ k) := Nat.mul_le_mul_left 2 hbdT
      _ = 2 ^ (k + 1) := by simp [pow_succ, Nat.mul_comm]
  have hsumR :
      (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) = (2 * boundarySize k T : ℝ) := by
    exact_mod_cast hsumNat
  have hcrossR : ((crossBoundaryEdges k S).card : ℝ) = 0 := by
    exact_mod_cast hcross
  have hsumGeTwoPowR :
      (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
        ((crossBoundaryEdges k S).card : ℝ) ≥ (2 ^ (k + 1) : ℝ) := by
    have htwoPowR : (2 * boundarySize k T : ℝ) ≥ (2 ^ (k + 1) : ℝ) := by
      exact_mod_cast hsumGeTwoPowNat
    calc
      (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
          ((crossBoundaryEdges k S).card : ℝ)
          = (2 * boundarySize k T : ℝ) := by simp [hsumR, hcrossR]
      _ ≥ (2 ^ (k + 1) : ℝ) := htwoPowR
  have hcard_le : (S.card : ℝ) ≤ (8 ^ (k + 1) : ℝ) := by
    have hn : S.card ≤ (carpetCells (k + 1)).card := Finset.card_le_card hS
    simpa [carpetCells_card] using
      (show (S.card : ℝ) ≤ ((carpetCells (k + 1)).card : ℝ) from by exact_mod_cast hn)
  have hroot_le :
      (S.card : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ (k + 1) : ℝ) := by
    have hmono :
        (S.card : ℝ) ^ (1/3 : ℝ) ≤ (8 ^ (k + 1) : ℝ) ^ (1/3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcard_le (by positivity)
    have h8 : (8 ^ (k + 1) : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ (k + 1) : ℝ) :=
      eight_pow_rpow_one_third_le_two_pow (k + 1)
    exact le_trans hmono h8
  calc
    (∑ i : Fin 8, (boundarySize k (blockSlice k i S) : ℝ)) +
        ((crossBoundaryEdges k S).card : ℝ)
        ≥ (2 ^ (k + 1) : ℝ) := hsumGeTwoPowR
    _ ≥ (S.card : ℝ) ^ (1/3 : ℝ) := hroot_le

theorem crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_separator_via_cantorCrossings
    (k : ℕ) (hk : k ≥ 1)
    (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S)
    (hsep : topBottomSeparator k T ∨ leftRightSeparator k T) :
    CrossBoundaryCompensationTarget k S := by
  rcases hsep with htb | hlr
  · exact crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_cantorSeparator
      k hk T S hS hprof (Or.inl (topBottomCantorSeparator_of_topBottomSeparator k T htb))
  · exact crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_cantorSeparator
      k hk T S hS hprof (Or.inr (leftRightCantorSeparator_of_leftRightSeparator k T hlr))

theorem crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_separator_via_directCantorCut
    (k : ℕ) (hk : k ≥ 1)
    (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S)
    (hhalf : 2 * S.card ≤ (carpetCells (k + 1)).card)
    (hsep : topBottomSeparator k T ∨ leftRightSeparator k T) :
    CrossBoundaryCompensationTarget k S := by
  rcases hsep with htb | hlr
  · exact
      crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_topBottomSeparator_via_cantorCut
        k hk T S hS hprof hhalf htb
  · exact
      crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_leftRightSeparator_via_cantorCut
        k hk T S hS hprof hhalf hlr

theorem heavy_case_one_third_of_recursiveZeroCrossProfile_separator_via_cantorCrossings
    (k : ℕ) (hk : k ≥ 1)
    (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S)
    (hsep : topBottomSeparator k T ∨ leftRightSeparator k T) :
    (boundarySize (k + 1) S : ℝ) ≥ (S.card : ℝ) ^ (1/3 : ℝ) := by
  have hcomp : CrossBoundaryCompensationTarget k S :=
    crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_separator_via_cantorCrossings
      k hk T S hS hprof hsep
  simpa [one_mul] using heavy_case_one_third_of_crossBoundary_compensation k S hS hcomp

theorem heavy_case_one_third_of_recursiveZeroCrossProfile_separator_via_directCantorCut
    (k : ℕ) (hk : k ≥ 1)
    (T S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hprof : recursiveZeroCrossProfile k T S)
    (hhalf : 2 * S.card ≤ (carpetCells (k + 1)).card)
    (hsep : topBottomSeparator k T ∨ leftRightSeparator k T) :
    (boundarySize (k + 1) S : ℝ) ≥ (S.card : ℝ) ^ (1/3 : ℝ) := by
  have hcomp : CrossBoundaryCompensationTarget k S :=
    crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_separator_via_directCantorCut
      k hk T S hS hprof hhalf hsep
  simpa [one_mul] using heavy_case_one_third_of_crossBoundary_compensation k S hS hcomp

theorem crossBoundaryCompensationTarget_of_separator_extremalProfile_hypothesis_via_cantorCrossings
    (hSep : ZeroCrossExtremalProfileSeparatorHypothesis)
    (k : ℕ) (hk : k ≥ 1)
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hhalf : 2 * S.card ≤ (carpetCells (k + 1)).card)
    (hcross : (crossBoundaryEdges k S).card = 0)
    (hbd : boundarySize (k + 1) S = 2 ^ (k + 1)) :
    CrossBoundaryCompensationTarget k S := by
  rcases hSep k hk S hS hhalf hcross hbd with ⟨T, hprof, hsep⟩
  exact
    crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_separator_via_cantorCrossings
      k hk T S hS hprof hsep

theorem crossBoundaryCompensationTarget_of_separator_extremalProfile_hypothesis_via_directCantorCut
    (hSep : ZeroCrossExtremalProfileSeparatorHypothesis)
    (k : ℕ) (hk : k ≥ 1)
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hhalf : 2 * S.card ≤ (carpetCells (k + 1)).card)
    (hcross : (crossBoundaryEdges k S).card = 0)
    (hbd : boundarySize (k + 1) S = 2 ^ (k + 1)) :
    CrossBoundaryCompensationTarget k S := by
  rcases hSep k hk S hS hhalf hcross hbd with ⟨T, hprof, hsep⟩
  exact
    crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_separator_via_directCantorCut
      k hk T S hS hprof hhalf hsep

theorem halfOccupancyMinimizer_crossBoundaryCompensationTarget_via_cantorCrossings
    (k : ℕ) (hk : k ≥ 1) :
    CrossBoundaryCompensationTarget k (halfOccupancyMinimizer (k + 1)) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 1) hk)
  exact
    crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_separator_via_cantorCrossings
      k hk (halfOccupancyMinimizer k) (halfOccupancyMinimizer (k + 1))
      (halfOccupancyMinimizer_subset (k + 1))
      (halfOccupancyMinimizer_has_recursiveZeroCrossProfile k hk0)
      (Or.inl (halfOccupancyMinimizer_topBottomSeparator k hk0))

theorem halfOccupancyMinimizer_crossBoundaryCompensationTarget_via_directCantorCut
    (k : ℕ) (hk : k ≥ 1) :
    CrossBoundaryCompensationTarget k (halfOccupancyMinimizer (k + 1)) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 1) hk)
  have hhalf : 2 * (halfOccupancyMinimizer (k + 1)).card ≤ (carpetCells (k + 1)).card := by
    exact (halfOccupancyMinimizer_zeroCrossExtremalProfile_package k hk0).2.1
  exact
    crossBoundaryCompensationTarget_of_recursiveZeroCrossProfile_separator_via_directCantorCut
      k hk (halfOccupancyMinimizer k) (halfOccupancyMinimizer (k + 1))
      (halfOccupancyMinimizer_subset (k + 1))
      (halfOccupancyMinimizer_has_recursiveZeroCrossProfile k hk0)
      hhalf
      (Or.inl (halfOccupancyMinimizer_topBottomSeparator k hk0))

theorem heavy_case_one_third_of_separator_extremalProfile_hypothesis_via_cantorCrossings
    (hSep : ZeroCrossExtremalProfileSeparatorHypothesis)
    (k : ℕ) (hk : k ≥ 1)
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hhalf : 2 * S.card ≤ (carpetCells (k + 1)).card)
    (hcross : (crossBoundaryEdges k S).card = 0)
    (hbd : boundarySize (k + 1) S = 2 ^ (k + 1)) :
    (boundarySize (k + 1) S : ℝ) ≥ (S.card : ℝ) ^ (1/3 : ℝ) := by
  have hcomp : CrossBoundaryCompensationTarget k S :=
    crossBoundaryCompensationTarget_of_separator_extremalProfile_hypothesis_via_cantorCrossings
      hSep k hk S hS hhalf hcross hbd
  simpa [one_mul] using heavy_case_one_third_of_crossBoundary_compensation k S hS hcomp

theorem heavy_case_one_third_of_separator_extremalProfile_hypothesis_via_directCantorCut
    (hSep : ZeroCrossExtremalProfileSeparatorHypothesis)
    (k : ℕ) (hk : k ≥ 1)
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ carpetCells (k + 1))
    (hhalf : 2 * S.card ≤ (carpetCells (k + 1)).card)
    (hcross : (crossBoundaryEdges k S).card = 0)
    (hbd : boundarySize (k + 1) S = 2 ^ (k + 1)) :
    (boundarySize (k + 1) S : ℝ) ≥ (S.card : ℝ) ^ (1/3 : ℝ) := by
  have hcomp : CrossBoundaryCompensationTarget k S :=
    crossBoundaryCompensationTarget_of_separator_extremalProfile_hypothesis_via_directCantorCut
      hSep k hk S hS hhalf hcross hbd
  simpa [one_mul] using heavy_case_one_third_of_crossBoundary_compensation k S hS hcomp

 theorem halfOccupancyMinimizer_one_third_via_cantorCrossings
    (k : ℕ) (hk : k ≥ 1) :
    (boundarySize (k + 1) (halfOccupancyMinimizer (k + 1)) : ℝ) ≥
      ((halfOccupancyMinimizer (k + 1)).card : ℝ) ^ (1/3 : ℝ) := by
  have hcomp : CrossBoundaryCompensationTarget k (halfOccupancyMinimizer (k + 1)) :=
    halfOccupancyMinimizer_crossBoundaryCompensationTarget_via_cantorCrossings k hk
  simpa [one_mul] using
    heavy_case_one_third_of_crossBoundary_compensation k
      (halfOccupancyMinimizer (k + 1))
      (halfOccupancyMinimizer_subset (k + 1)) hcomp

 theorem heavyCounterexampleK2_cantorCrossings_exact :
    cantorRowCrossings 2 heavyCounterexampleK2 = 3 ∧
      cantorColCrossings 2 heavyCounterexampleK2 = 3 ∧
      heavyCounterexampleK2.card = 47 := by
  native_decide

 theorem heavyCounterexampleK2_cantorCrossings_sum_ge_four :
    cantorRowCrossings 2 heavyCounterexampleK2 + cantorColCrossings 2 heavyCounterexampleK2 ≥ 4 := by
  native_decide

 theorem heavyInteriorCounterexampleK3_heavySlice_cantorCrossings_sum_ge_eight :
    let i0 : Fin 8 := ⟨0, by decide⟩
    let T := blockSlice 3 i0 heavyInteriorCounterexampleK3
    cantorRowCrossings 3 T + cantorColCrossings 3 T ≥ 8 := by
  native_decide

 theorem heavyInteriorCounterexampleK3_heavySlice_cantorCrossings_exact :
    let i0 : Fin 8 := ⟨0, by decide⟩
    let T := blockSlice 3 i0 heavyInteriorCounterexampleK3
    cantorRowCrossings 3 T = 7 ∧ cantorColCrossings 3 T = 7 ∧ T.card = 410 := by
  native_decide

 theorem heavyInteriorCounterexampleK3_heavySlice_cantorCrossings_sum_eq_fourteen :
    let i0 : Fin 8 := ⟨0, by decide⟩
    let T := blockSlice 3 i0 heavyInteriorCounterexampleK3
    cantorRowCrossings 3 T + cantorColCrossings 3 T = 14 := by
  native_decide

 theorem heavyInteriorCounterexampleK3_heavySlice_cantorCrossings_max_eq_seven :
    let i0 : Fin 8 := ⟨0, by decide⟩
    let T := blockSlice 3 i0 heavyInteriorCounterexampleK3
    max (cantorRowCrossings 3 T) (cantorColCrossings 3 T) = 7 := by
  native_decide

 theorem heavyInteriorCounterexampleK3_heavySlice_boundary_ge_cuberoot_via_cantorCrossings :
    let i0 : Fin 8 := ⟨0, by decide⟩
    let T := blockSlice 3 i0 heavyInteriorCounterexampleK3
    (boundarySize 3 T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ) := by
  let i0 : Fin 8 := ⟨0, by decide⟩
  let T := blockSlice 3 i0 heavyInteriorCounterexampleK3
  change (boundarySize 3 T : ℝ) ≥ (T.card : ℝ) ^ (1/3 : ℝ)
  have hsumNat : cantorRowCrossings 3 T + cantorColCrossings 3 T = 14 := by
    native_decide
  have hcube : (T.card : ℝ) ^ (1/3 : ℝ) ≤ 8 := by
    have hcard : T.card = 410 := by
      native_decide
    rw [hcard]
    have hcard_le : (410 : ℝ) ≤ (8 ^ 3 : ℝ) := by
      norm_num
    have hmono : (410 : ℝ) ^ (1/3 : ℝ) ≤ (8 ^ 3 : ℝ) ^ (1/3 : ℝ) := by
      exact Real.rpow_le_rpow (by positivity) hcard_le (show 0 ≤ (1/3 : ℝ) by norm_num)
    have h8 : (8 ^ 3 : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ 3 : ℝ) :=
      eight_pow_rpow_one_third_le_two_pow 3
    calc
      (410 : ℝ) ^ (1/3 : ℝ) ≤ (2 ^ 3 : ℝ) := le_trans hmono h8
      _ = 8 := by norm_num
  have hsum : ((cantorRowCrossings 3 T + cantorColCrossings 3 T : ℕ) : ℝ) ≥
      (T.card : ℝ) ^ (1/3 : ℝ) := by
    rw [hsumNat]
    linarith
  exact boundary_ge_cuberoot_of_cantorCrossings_sum 3 T hsum

 theorem cantorCrossings_full_carpetCells_one_exact :
    cantorRowCrossings 1 (carpetCells 1) = 0 ∧
      cantorColCrossings 1 (carpetCells 1) = 0 := by
  native_decide

theorem not_universal_cantorCrossings_sum_ge_cuberoot_on_arbitrary_subsets_k1 :
    ¬ ∀ T : Finset (ℕ × ℕ), T ⊆ carpetCells 1 →
        ((cantorRowCrossings 1 T + cantorColCrossings 1 T : ℕ) : ℝ) ≥
          (T.card : ℝ) ^ (1/3 : ℝ) := by
  intro h
  have hfull := h (carpetCells 1) (by intro p hp; exact hp)
  rcases cantorCrossings_full_carpetCells_one_exact with ⟨hrow, hcol⟩
  rw [hrow, hcol] at hfull
  have hpos8 : 0 < (8 : ℝ) ^ (1/3 : ℝ) := by
    positivity
  have hpos : 0 < ((carpetCells 1).card : ℝ) ^ (1/3 : ℝ) := by
    simpa [carpetCells_card] using hpos8
  linarith

def k1OuterCrossingsPlusLevelZeroSliceBoundaryScore (T : Finset (ℕ × ℕ)) : ℕ :=
  cantorRowCrossings 1 T + cantorColCrossings 1 T +
    ∑ i : Fin 8, boundarySize 0 (blockSlice 0 i T)

def k1OuterCrossingsPlusLevelZeroSliceBoundaryCheck : Bool :=
  ((carpetCells 1).powerset.filter fun T =>
    decide (1 ≤ T.card) &&
      decide (2 * T.card ≤ (carpetCells 1).card) &&
      !decide (T.card ≤ (k1OuterCrossingsPlusLevelZeroSliceBoundaryScore T) ^ 3)).card == 0

theorem k1OuterCrossingsPlusLevelZeroSliceBoundaryCheck_false :
    k1OuterCrossingsPlusLevelZeroSliceBoundaryCheck = false := by
  native_decide

def singleInteriorBlockCounterexampleK1 : Finset (ℕ × ℕ) :=
  {(0, 1)}

theorem singleInteriorBlockCounterexampleK1_exact :
    singleInteriorBlockCounterexampleK1 ⊆ carpetCells 1 ∧
      1 ≤ singleInteriorBlockCounterexampleK1.card ∧
      2 * singleInteriorBlockCounterexampleK1.card ≤ (carpetCells 1).card ∧
      cantorRowCrossings 1 singleInteriorBlockCounterexampleK1 = 0 ∧
      cantorColCrossings 1 singleInteriorBlockCounterexampleK1 = 0 ∧
      (∑ i : Fin 8, boundarySize 0 (blockSlice 0 i singleInteriorBlockCounterexampleK1)) = 0 ∧
      k1OuterCrossingsPlusLevelZeroSliceBoundaryScore singleInteriorBlockCounterexampleK1 = 0 := by
  native_decide

theorem not_universal_k1OuterCrossingsPlusLevelZeroSliceBoundary_cube_bound :
    ¬ ∀ T : Finset (ℕ × ℕ), T ⊆ carpetCells 1 →
        1 ≤ T.card →
        2 * T.card ≤ (carpetCells 1).card →
        T.card ≤ (k1OuterCrossingsPlusLevelZeroSliceBoundaryScore T) ^ 3 := by
  intro h
  rcases singleInteriorBlockCounterexampleK1_exact with
    ⟨hsub, hne, hhalf, hrow, hcol, hslice, hscore⟩
  have hbad := h singleInteriorBlockCounterexampleK1 hsub hne hhalf
  rw [hscore] at hbad
  omega

def heavyCantorSmallSideCounterexampleK1 : Finset (ℕ × ℕ) :=
  {(0, 0), (0, 1), (0, 2), (2, 0), (2, 2)}

theorem heavyCantorSmallSideCounterexampleK1_exact :
    heavyCantorSmallSideCounterexampleK1 ⊆ carpetCells 1 ∧
      (carpetCells 1).card < 2 * heavyCantorSmallSideCounterexampleK1.card ∧
      smallSideCard 1 heavyCantorSmallSideCounterexampleK1 = 3 ∧
      cantorRowCrossings 1 heavyCantorSmallSideCounterexampleK1 = 0 ∧
      cantorColCrossings 1 heavyCantorSmallSideCounterexampleK1 = 0 ∧
      boundarySize 1 heavyCantorSmallSideCounterexampleK1 = 6 := by
  native_decide

theorem not_universal_heavy_smallSide_cantorCrossings_cube_bound_k1 :
    ¬ ∀ T : Finset (ℕ × ℕ), T ⊆ carpetCells 1 →
        (carpetCells 1).card < 2 * T.card →
        smallSideCard 1 T ≤ (cantorRowCrossings 1 T + cantorColCrossings 1 T) ^ 3 := by
  intro h
  rcases heavyCantorSmallSideCounterexampleK1_exact with
    ⟨hsub, hheavy, hsmall, hrow, hcol, _hbd⟩
  have hbad := h heavyCantorSmallSideCounterexampleK1 hsub hheavy
  rw [hsmall, hrow, hcol] at hbad
  norm_num at hbad

theorem halfOccupancyMinimizer_one_third_via_directCantorCut
    (k : ℕ) (hk : k ≥ 1) :
    (boundarySize (k + 1) (halfOccupancyMinimizer (k + 1)) : ℝ) ≥
      ((halfOccupancyMinimizer (k + 1)).card : ℝ) ^ (1/3 : ℝ) := by
  have hcomp : CrossBoundaryCompensationTarget k (halfOccupancyMinimizer (k + 1)) :=
    halfOccupancyMinimizer_crossBoundaryCompensationTarget_via_directCantorCut k hk
  simpa [one_mul] using
    (heavy_case_one_third_of_crossBoundary_compensation k
      (halfOccupancyMinimizer (k + 1))
      (halfOccupancyMinimizer_subset (k + 1)) hcomp)
