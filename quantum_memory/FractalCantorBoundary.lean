import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Tactic

namespace FractalCantorBoundary

def blockOffsets : Finset (ℕ × ℕ) :=
  {(0,0), (0,1), (0,2), (1,0), (1,2), (2,0), (2,1), (2,2)}

def carpetCells : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, 0)}
  | k + 1 =>
    let prev := carpetCells k
    let side := 3 ^ k
    prev.biUnion fun (r, c) =>
      blockOffsets.image fun (dr, dc) => (r + dr * side, c + dc * side)

def cellAdj (a b : ℕ × ℕ) : Bool :=
  (a.1 == b.1 && a.2 + 1 == b.2) ||
  (a.1 + 1 == b.1 && a.2 == b.2)

def carpetEdges (k : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (carpetCells k).biUnion fun a =>
    ((carpetCells k).filter fun b => cellAdj a b).image fun b => (a, b)

def boundary (k : ℕ) (S : Finset (ℕ × ℕ)) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (carpetEdges k).filter fun (a, b) =>
    (a ∈ S && b ∉ S) || (a ∉ S && b ∈ S)

def boundarySize (k : ℕ) (S : Finset (ℕ × ℕ)) : ℕ :=
  (boundary k S).card

theorem mem_carpetEdges_iff (k : ℕ) (a b : ℕ × ℕ) :
    (a, b) ∈ carpetEdges k ↔
      a ∈ carpetCells k ∧ b ∈ carpetCells k ∧ cellAdj a b = true := by
  simp [carpetEdges]

def blockOffset : Fin 8 → ℕ × ℕ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (0, 2)
  | ⟨3, _⟩ => (1, 0)
  | ⟨4, _⟩ => (1, 2)
  | ⟨5, _⟩ => (2, 0)
  | ⟨6, _⟩ => (2, 1)
  | ⟨7, _⟩ => (2, 2)

@[simp] theorem blockOffset_fin0 : blockOffset (0 : Fin 8) = (0, 0) := by decide
@[simp] theorem blockOffset_fin1 : blockOffset (1 : Fin 8) = (0, 1) := by decide
@[simp] theorem blockOffset_fin2 : blockOffset (2 : Fin 8) = (0, 2) := by decide
@[simp] theorem blockOffset_fin3 : blockOffset (3 : Fin 8) = (1, 0) := by decide
@[simp] theorem blockOffset_fin4 : blockOffset (4 : Fin 8) = (1, 2) := by decide
@[simp] theorem blockOffset_fin5 : blockOffset (5 : Fin 8) = (2, 0) := by decide
@[simp] theorem blockOffset_fin6 : blockOffset (6 : Fin 8) = (2, 1) := by decide
@[simp] theorem blockOffset_fin7 : blockOffset (7 : Fin 8) = (2, 2) := by decide

def blockTranslate (k : ℕ) (i : Fin 8) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + (blockOffset i).1 * 3 ^ k, p.2 + (blockOffset i).2 * 3 ^ k)

def subcarpet (k : ℕ) (block : Fin 8) : Finset (ℕ × ℕ) :=
  (carpetCells k).image (blockTranslate k block)

theorem blockOffsets_eq_image_blockOffset :
    blockOffsets = (Finset.univ.image blockOffset) := by
  native_decide

theorem mem_carpetCells_succ_of_mem_subcarpet (k : ℕ) {i : Fin 8} {x : ℕ × ℕ}
    (hx : x ∈ subcarpet k i) :
    x ∈ carpetCells (k + 1) := by
  rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
  have hoff : blockOffset i ∈ blockOffsets := by
    fin_cases i <;> decide
  have hxBi :
      (z.1 + (blockOffset i).1 * 3 ^ k, z.2 + (blockOffset i).2 * 3 ^ k) ∈
        (carpetCells k).biUnion
          (fun p => blockOffsets.image fun o =>
            (p.1 + o.1 * 3 ^ k, p.2 + o.2 * 3 ^ k)) := by
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr ⟨blockOffset i, hoff, rfl⟩⟩
  simpa [carpetCells, blockTranslate, Prod.mk.injEq] using hxBi

def cantorRows : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 =>
      let side := 3 ^ k
      cantorRows k ∪ (cantorRows k).image (fun r => r + 2 * side)

theorem mem_cantorRows_lt (k : ℕ) {r : ℕ} (hr : r ∈ cantorRows k) : r < 3 ^ k := by
  revert r
  induction k with
  | zero =>
      intro r hr
      simp [cantorRows] at hr
      rcases hr with rfl
      simp
  | succ k ih =>
      intro r hr
      dsimp [cantorRows] at hr
      rcases Finset.mem_union.mp hr with hr | hr
      · have hk : r < 3 ^ k := ih hr
        have : r < (3 ^ k) * 3 := by
          exact lt_of_lt_of_le hk (by omega)
        simpa [pow_succ, Nat.mul_assoc] using this
      · rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩
        have hslt : s < 3 ^ k := ih (r := s) hs
        have : s + 2 * (3 ^ k) < (3 ^ k) * 3 := by omega
        simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this

theorem cantorRows_card (k : ℕ) : (cantorRows k).card = 2 ^ k := by
  induction k with
  | zero =>
      simp [cantorRows]
  | succ k ih =>
      classical
      let side : ℕ := 3 ^ k
      have hinj : Function.Injective (fun r : ℕ => r + 2 * side) := by
        intro a b h
        exact Nat.add_right_cancel h
      have hdisj : Disjoint (cantorRows k) ((cantorRows k).image (fun r => r + 2 * side)) := by
        refine Finset.disjoint_left.mpr ?_
        intro r hrA hrB
        rcases Finset.mem_image.mp hrB with ⟨s, hs, hEq⟩
        have hrlt : r < side := by
          simpa [side] using mem_cantorRows_lt k hrA
        have hslt : s < side := by
          simpa [side] using mem_cantorRows_lt k hs
        have hge : side ≤ s + 2 * side := by omega
        have : r < s + 2 * side := lt_of_lt_of_le hrlt hge
        exact (ne_of_lt this) (hEq.symm)
      have hcardImg : ((cantorRows k).image (fun r => r + 2 * side)).card = (cantorRows k).card := by
        simpa using (Finset.card_image_of_injective (s := cantorRows k) (f := fun r => r + 2 * side) hinj)
      have : (cantorRows (k + 1)).card = (cantorRows k).card + (cantorRows k).card := by
        simp [cantorRows, side, Finset.card_union_of_disjoint hdisj, hcardImg]
      simp [this, ih, pow_succ, two_mul, Nat.mul_comm]

def topBlockIndex : Fin 3 → Fin 8
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩

def bottomBlockIndex : Fin 3 → Fin 8
  | ⟨0, _⟩ => ⟨5, by decide⟩
  | ⟨1, _⟩ => ⟨6, by decide⟩
  | ⟨2, _⟩ => ⟨7, by decide⟩

theorem blockOffset_topBlockIndex (d : Fin 3) : blockOffset (topBlockIndex d) = (0, d.1) := by
  fin_cases d <;> decide

theorem blockOffset_bottomBlockIndex (d : Fin 3) : blockOffset (bottomBlockIndex d) = (2, d.1) := by
  fin_cases d <;> decide

theorem mem_carpetCells_of_mem_cantorRows (k : ℕ) {r c : ℕ}
    (hr : r ∈ cantorRows k) (hc : c < 3 ^ k) :
    (r, c) ∈ carpetCells k := by
  revert r c
  induction k with
  | zero =>
      intro r c hr hc
      simp [cantorRows] at hr
      rcases hr with rfl
      have : c = 0 := by omega
      subst this
      simp [carpetCells]
  | succ k ih =>
      intro r c hr hc
      classical
      set side : ℕ := 3 ^ k
      have side_pos : 0 < side := by
        dsimp [side]
        positivity
      have hc' : c < side * 3 := by
        simpa [side, pow_succ, Nat.mul_assoc] using hc
      set dc : ℕ := c / side
      set t : ℕ := c % side
      have htlt : t < side := by
        simpa [t] using Nat.mod_lt c side_pos
      have hdc : dc < 3 := by
        have : c / side < 3 := Nat.div_lt_of_lt_mul hc'
        simpa [dc] using this
      have hdecomp : c = t + dc * side := by
        have := (Nat.mod_add_div c side).symm
        simpa [t, dc, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_left_comm, Nat.mul_assoc] using this
      let dFin : Fin 3 := ⟨dc, hdc⟩
      dsimp [cantorRows] at hr
      rcases Finset.mem_union.mp hr with hrTop | hrBot
      · have hz : (r, t) ∈ carpetCells k := ih (r := r) (c := t) hrTop (by simpa [side] using htlt)
        let i : Fin 8 := topBlockIndex dFin
        have hxSub : blockTranslate k i (r, t) ∈ subcarpet k i := by
          refine Finset.mem_image.mpr ?_
          exact ⟨(r, t), hz, rfl⟩
        have hxCell : blockTranslate k i (r, t) ∈ carpetCells (k + 1) :=
          mem_carpetCells_succ_of_mem_subcarpet k hxSub
        have hOff : blockOffset i = (0, dc) := by
          simpa [i, dFin] using blockOffset_topBlockIndex dFin
        have hxEq : blockTranslate k i (r, t) = (r, c) := by
          have : blockTranslate k i (r, t) = (r, t + dc * side) := by
            simp [blockTranslate, hOff, side, Nat.mul_comm]
          simp [this, hdecomp.symm]
        simpa [hxEq] using hxCell
      · rcases Finset.mem_image.mp hrBot with ⟨s, hs, rfl⟩
        have hz : (s, t) ∈ carpetCells k := ih (r := s) (c := t) hs (by simpa [side] using htlt)
        let i : Fin 8 := bottomBlockIndex dFin
        have hxSub : blockTranslate k i (s, t) ∈ subcarpet k i := by
          refine Finset.mem_image.mpr ?_
          exact ⟨(s, t), hz, rfl⟩
        have hxCell : blockTranslate k i (s, t) ∈ carpetCells (k + 1) :=
          mem_carpetCells_succ_of_mem_subcarpet k hxSub
        have hOff : blockOffset i = (2, dc) := by
          simpa [i, dFin] using blockOffset_bottomBlockIndex dFin
        have hxEq : blockTranslate k i (s, t) = (s + 2 * side, c) := by
          have : blockTranslate k i (s, t) = (s + 2 * side, t + dc * side) := by
            simp [blockTranslate, hOff, side, Nat.mul_comm]
          simp [this, hdecomp.symm]
        simpa [hxEq] using hxCell

theorem cellAdj_right (r c : ℕ) : cellAdj (r, c) (r, c + 1) = true := by
  simp [cellAdj]

theorem rowEdge_mem_carpetEdges (k r c : ℕ)
    (h₁ : (r, c) ∈ carpetCells k) (h₂ : (r, c + 1) ∈ carpetCells k) :
    ((r, c), (r, c + 1)) ∈ carpetEdges k := by
  have : cellAdj (r, c) (r, c + 1) = true := cellAdj_right r c
  exact (mem_carpetEdges_iff k (r, c) (r, c + 1)).2 ⟨h₁, h₂, this⟩

theorem exists_adjacent_diff_of_mem0_not_mem_last
    (n : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (h0 : p 0) (hn : ¬ p n) :
    ∃ m < n, p m ≠ p (m + 1) := by
  classical
  by_contra h
  have hstep : ∀ m < n, p m = p (m + 1) := by
    intro m hm
    by_contra hne
    exact h ⟨m, hm, hne⟩
  have hprop : ∀ m ≤ n, p m = p 0 := by
    intro m hm
    induction m with
    | zero => simp [h0]
    | succ m ih =>
        have hm' : m < n := by omega
        have hsm : p m = p (m + 1) := hstep m hm'
        simpa [hsm] using ih (by omega)
  have : p n = p 0 := hprop n (le_rfl)
  exact hn (by simpa [this] using h0)

def fillsLeftCantorFace (k : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  ∀ r : ℕ, r ∈ cantorRows k → (r, 0) ∈ T

def avoidsRightCantorFace (k : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  ∀ r : ℕ, r ∈ cantorRows k → (r, 3 ^ k - 1) ∉ T

def leftRightCantorSeparator (k : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  fillsLeftCantorFace k T ∧ avoidsRightCantorFace k T

theorem exists_boundaryEdge_on_cantorRow_of_endpoints (k : ℕ) (T : Finset (ℕ × ℕ)) (r : ℕ)
    (hr : r ∈ cantorRows k) (h0 : (r, 0) ∈ T) (hn : (r, 3 ^ k - 1) ∉ T) :
    ∃ e : ((ℕ × ℕ) × (ℕ × ℕ)), e ∈ boundary k T ∧ e.1.1 = r := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    exfalso
    have : (r, 0) = (r, 3 ^ 0 - 1) := by simp
    simpa [this] using hn h0
  let n : ℕ := 3 ^ k - 1
  have hnlt : n < 3 ^ k := by
    dsimp [n]
    have hpos : 0 < 3 ^ k := by
      positivity
    omega
  have hn' : (r, n) ∉ T := by simpa [n] using hn
  have hex :
      ∃ m < n, ((r, m) ∈ T) ≠ ((r, m + 1) ∈ T) := by
    have := exists_adjacent_diff_of_mem0_not_mem_last n (fun c => (r, c) ∈ T) h0 hn'
    simpa using this
  rcases hex with ⟨m, hm, hdiff⟩
  have hcell₁ : (r, m) ∈ carpetCells k := mem_carpetCells_of_mem_cantorRows k hr (lt_trans hm hnlt)
  have hcell₂ : (r, m + 1) ∈ carpetCells k := by
    have : m + 1 < 3 ^ k := by omega
    exact mem_carpetCells_of_mem_cantorRows k hr this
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
  refine ⟨e, heB, ?_⟩
  simp [e]

theorem boundary_ge_two_pow_of_leftRightCantorSeparator (k : ℕ) (T : Finset (ℕ × ℕ))
    (_hT : T ⊆ carpetCells k) (hsep : leftRightCantorSeparator k T) :
    boundarySize k T ≥ 2 ^ k := by
  classical
  let g : {r // r ∈ cantorRows k} → ((ℕ × ℕ) × (ℕ × ℕ)) :=
    fun rr =>
      Classical.choose (exists_boundaryEdge_on_cantorRow_of_endpoints k T rr.1 rr.2
        (hsep.1 rr.1 rr.2) (hsep.2 rr.1 rr.2))
  have hg_mem : ∀ rr : {r // r ∈ cantorRows k}, g rr ∈ boundary k T ∧ (g rr).1.1 = rr.1 := by
    intro rr
    simpa [g] using
      (Classical.choose_spec (exists_boundaryEdge_on_cantorRow_of_endpoints k T rr.1 rr.2
        (hsep.1 rr.1 rr.2) (hsep.2 rr.1 rr.2)))
  have hg_inj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    have ha : (g a).1.1 = a.1 := (hg_mem a).2
    have hb : (g b).1.1 = b.1 := (hg_mem b).2
    exact by
      simpa [ha, hb] using congrArg (fun e => e.1.1) hab
  let E : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (cantorRows k).attach.image g
  have hEsub : E ⊆ boundary k T := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨rr, _hrr, rfl⟩
    exact (hg_mem rr).1
  have hcardE : E.card = (cantorRows k).card := by
    simpa [E] using
      (Finset.card_image_of_injective (s := (cantorRows k).attach) (f := g) hg_inj)
  have hle : E.card ≤ (boundary k T).card := Finset.card_le_card hEsub
  have hEcard : E.card = 2 ^ k := by
    simp [hcardE, cantorRows_card]
  have : (2 ^ k : ℕ) ≤ (boundary k T).card := by
    simpa [hEcard] using hle
  simpa [boundarySize] using this

end FractalCantorBoundary
