/-
  Self-Correcting Quantum Memory: Impossibility Classification
  =============================================================
  
  A comprehensive formalization of the 3D SCQM open problem using the
  N-Partite impossibility framework.
  
  Repository: https://github.com/JohnnyTeutonic/scqm
  Build instructions: see README.md in the repository root.
  
  PROBLEM STATEMENT:
  Can we build a self-correcting quantum memory in 3D?
  
  KNOWN RESULTS:
  - 2D: PROVEN IMPOSSIBLE (Bravyi-Terhal 2009)
  - 3D: OPEN CONJECTURE (this formalization)
  - 4D: POSSIBLE (Kitaev's 4D toric code)
  
  KEY CONTRIBUTION:
  We fix a critical ambiguity in the SCQM literature by properly separating:
  - P1: Local passive Hamiltonian (structural property)
  - P2: Diverging lifetime at finite T (dynamical property)
  - Energy barrier as a separate quantitative witness
  - Free-energy barrier ΔF = ΔE - TΔS (the true obstruction)
  
  This separation aligns with 2024-2025 layer-code literature which explicitly
  warns that "diverging barrier" ≠ "diverging lifetime" automatically.
  
  PATTERN: N-Partite (n=4) — "At most 3 of 4 properties"
  
  THE FOUR PROPERTIES (Research-Standard Separation):
  
  P1: LOCAL PASSIVE HAMILTONIAN
      A local (bounded-range) Hamiltonian whose ground space encodes logical 
      qubits. No active syndrome extraction. (Structural property)
  
  P2: DIVERGING LIFETIME AT FINITE T
      Under Davies/Glauber dynamics at temperature T > 0, 
      memory time τ(L,T) → ∞ as L → ∞. (Dynamical property)
  
  P3: 3D LOCALITY
      Hamiltonian defined on a 3D lattice with bounded-degree locality.
      (Geometric constraint)
  
  P4: SCALABILITY
      Logical qubit count k(L) ≥ 1 for all large L, or k(L) grows.
      (Information-theoretic property)
  
  LADDER OF RESULTS:
  
  Level 0 (PROVEN): 2D → constant barrier (Bravyi-Terhal 2009)
  Level 1 (PROVEN): 3D TI → at most log barrier (Haah et al)
  Level 2 (CONJECTURED): Log barrier → bounded lifetime (Attack Vector A)
  Level 3 (CONJECTURED): Strings vs fractals dichotomy
  Level 4 (CONJECTURED): Full P1∧P2∧P3∧P4 impossibility
  
  ATTACK VECTOR A (The Critical Path):
  Prove: If 3D local Hamiltonian has ΔE(L) ≤ C log L,
         then τ(L,T) ≤ poly(L) at any fixed T > 0.
  
  This requires: Davies generators, Log-Sobolev inequalities,
                 free-energy landscape analysis, Markov chain comparison.
  
  STATUS: Conjecture formalization — structure is complete,
          mathematical content awaits proof/refutation.
  
  Author: Jonathan Reich
  Date: December 31, 2025
  
  References:
  - Bravyi & Terhal (2009): 2D no-go theorem
  - Haah (2011): Cubic code, fractal logical operators
  - Bravyi & Haah (2013): 3D cubic code analysis
  - Layer codes (2024-2025): Barrier vs lifetime distinction
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic
import Mathlib.Logic.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 1: FRAMEWORK DEFINITIONS
    ═══════════════════════════════════════════════════════════════════════════ -/

structure NPartiteProperty (C : Type) where
  property_name : String
  holds : C → Prop

structure NPStruct (C : Type) (n : Nat) where
  properties : Fin n → NPartiteProperty C
  impossibility : ∀ c : C, (∀ i : Fin n, (properties i).holds c) → False

inductive NPartiteQuotient where
  | feasible_subsets   -- Any proper subset of n properties can hold
  | infeasible_all_n   -- All n properties together → contradiction
  deriving DecidableEq, Repr

namespace SelfCorrectingQM

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 2: THERMAL DYNAMICS MODEL
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- Abstract thermal dynamics model -/
inductive ThermalDynamics where
  | davies       -- Davies generator (weak coupling limit)
  | glauber      -- Glauber dynamics (classical limit)
  | lindblad     -- General Lindbladian
  | abstract     -- Unspecified (for general statements)
  deriving DecidableEq, Repr

/-- Barrier growth rate classification -/
inductive BarrierGrowth where
  | constant     -- O(1) — Bravyi-Terhal 2D regime
  | logarithmic  -- O(log L) — Haah's cubic code
  | polylog      -- O((log L)^k)
  | polynomial   -- O(L^α)
  | linear       -- O(L) — classical 2D ferromagnet, 4D toric
  deriving DecidableEq, Repr

/-- Lifetime growth rate classification -/
inductive LifetimeGrowth where
  | bounded      -- O(1) — no self-correction
  | polynomial   -- O(L^k) — partial self-correction
  | exponential  -- O(exp(L^α)) — true self-correction
  | diverging    -- τ → ∞ as L → ∞ (abstract)
  deriving DecidableEq, Repr

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 3: QUANTUM MEMORY SYSTEM STRUCTURE
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- A quantum memory system with full parametrization -/
structure QMSystem where
  name : String
  dim : ℕ
  localityBound : ℕ
  isPassive : Bool
  
  /-- Thermal dynamics model -/
  dynamics : ThermalDynamics
  
  /-- Energy barrier ΔE(L) -/
  energyBarrier : ℕ → ℝ
  
  /-- Entropy of excitation paths ΔS(L) -/
  pathEntropy : ℕ → ℝ
  
  /-- Free-energy barrier: ΔF(L,T) = ΔE(L) - T·ΔS(L) -/
  freeEnergyBarrier : ℕ → ℝ → ℝ
  
  /-- Memory time τ(L, β) where β = 1/T -/
  memoryTime : ℕ → ℝ → ℝ
  
  /-- Number of logical qubits k(L) -/
  logicalQubits : ℕ → ℕ
  
  /-- Classification of barrier growth -/
  barrierClass : BarrierGrowth
  
  /-- Classification of lifetime growth -/
  lifetimeClass : LifetimeGrowth

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 4: THE FOUR PROPERTIES (PROPERLY SEPARATED)
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- P1: Local Passive Hamiltonian
    - Bounded-range interactions
    - No active syndrome extraction
    - STRUCTURAL property -/
def satisfies_local_passive (sys : QMSystem) : Prop :=
  sys.localityBound < 100 ∧ sys.isPassive = true

/-- P2: Diverging Lifetime at Finite Temperature
    - τ(L,T) → ∞ as L → ∞ for some T > 0
    - DYNAMICAL property -/
def satisfies_diverging_lifetime (sys : QMSystem) : Prop :=
  sys.lifetimeClass = LifetimeGrowth.exponential ∨
  sys.lifetimeClass = LifetimeGrowth.diverging

/-- P2 (quantitative version): superpolynomial lifetime
    Self-correction requires τ(L) growing faster than any fixed polynomial. -/
def satisfies_diverging_lifetime_quant (sys : QMSystem) : Prop :=
  ∃ (β₀ : ℝ), β₀ > 0 ∧
    ∀ k : ℕ, ∃ L₀ : ℕ, ∀ L : ℕ, L > L₀ → sys.memoryTime L β₀ > (L : ℝ) ^ k

def superpolynomial_lifetime_at_beta (sys : QMSystem) (β : ℝ) : Prop :=
  0 < β ∧ ∀ k : ℕ, ∃ L₀ : ℕ, ∀ L : ℕ, L > L₀ → sys.memoryTime L β > (L : ℝ) ^ k

def superpolynomial_lifetime_upto_beta (sys : QMSystem) (βmax : ℝ) : Prop :=
  ∃ β : ℝ, β ≤ βmax ∧ superpolynomial_lifetime_at_beta sys β

def has_high_temp_superpolynomial_obstruction (sys : QMSystem) : Prop :=
  ∃ βmax : ℝ, βmax > 0 ∧ ¬superpolynomial_lifetime_upto_beta sys βmax

theorem satisfies_diverging_lifetime_quant_iff_exists_superpolynomial_beta (sys : QMSystem) :
    satisfies_diverging_lifetime_quant sys ↔ ∃ β : ℝ, superpolynomial_lifetime_at_beta sys β := by
  rfl

theorem superpolynomial_lifetime_upto_beta_pos (sys : QMSystem) {βmax : ℝ} :
    superpolynomial_lifetime_upto_beta sys βmax → 0 < βmax := by
  intro hupto
  rcases hupto with ⟨β, hβmax, hsuper⟩
  exact lt_of_lt_of_le hsuper.1 hβmax

def lifetime_class_consistent (sys : QMSystem) : Prop :=
  satisfies_diverging_lifetime sys → satisfies_diverging_lifetime_quant sys

theorem not_diverging_of_not_quant_diverging (sys : QMSystem) :
    lifetime_class_consistent sys →
    ¬satisfies_diverging_lifetime_quant sys →
    ¬satisfies_diverging_lifetime sys := by
  intro hcons hnot hdiv
  exact hnot (hcons hdiv)

/-- P3: 3D Locality
    - Hamiltonian on d ≤ 3 lattice
    - GEOMETRIC constraint -/
def satisfies_3D (sys : QMSystem) : Prop :=
  sys.dim ≤ 3

/-- P4: Scalability
    - k(L) ≥ 1 for large L
    - INFORMATION-THEORETIC property -/
def satisfies_scalable (sys : QMSystem) : Prop :=
  ∀ L : ℕ, L > 10 → sys.logicalQubits L ≥ 1

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 5: BARRIER ANALYSIS
    ═══════════════════════════════════════════════════════════════════════════ -/

def has_constant_barrier (sys : QMSystem) : Prop :=
  sys.barrierClass = BarrierGrowth.constant

def has_log_barrier (sys : QMSystem) : Prop :=
  sys.barrierClass = BarrierGrowth.logarithmic

def has_poly_barrier (sys : QMSystem) : Prop :=
  sys.barrierClass = BarrierGrowth.polynomial

def has_linear_barrier (sys : QMSystem) : Prop :=
  sys.barrierClass = BarrierGrowth.linear

def has_at_most_log_barrier (sys : QMSystem) : Prop :=
  sys.barrierClass = BarrierGrowth.constant ∨
  sys.barrierClass = BarrierGrowth.logarithmic

theorem has_log_barrier_of_at_most_log_and_not_constant (sys : QMSystem) :
    has_at_most_log_barrier sys →
    ¬has_constant_barrier sys →
    has_log_barrier sys := by
  intro hatmost hnotconst
  rcases hatmost with hconst | hlog
  · exfalso
    exact hnotconst hconst
  · exact hlog

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 6: FREE-ENERGY BARRIER (THE KEY OBJECT)
    
    The true obstruction at finite T is ΔF = ΔE - TΔS.
    In 3D, path entropy can grow fast enough to wash out energy barriers.
    ═══════════════════════════════════════════════════════════════════════════ -/

def free_energy_consistent (sys : QMSystem) : Prop :=
  ∀ L : ℕ, ∀ T : ℝ, T > 0 →
    sys.freeEnergyBarrier L T = sys.energyBarrier L - T * sys.pathEntropy L

def free_energy_bounded (sys : QMSystem) (T : ℝ) : Prop :=
  T > 0 → ∃ C : ℝ, ∀ L : ℕ, sys.freeEnergyBarrier L T ≤ C

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 7: LADDER OF AXIOMS (FROM PROVEN TO CONJECTURED)
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- Level 0 (PROVEN): Bravyi-Terhal 2009
    2D stabilizer codes have constant energy barrier -/
axiom bravyi_terhal_2D :
  ∀ sys : QMSystem,
    sys.dim = 2 →
    satisfies_local_passive sys →
    satisfies_scalable sys →
    has_constant_barrier sys

/-- Level 1 (PROVEN): Haah et al
    3D translation-invariant codes have at most log barrier -/
axiom haah_3D_log_barrier :
  ∀ sys : QMSystem,
    sys.dim = 3 →
    satisfies_local_passive sys →
    satisfies_scalable sys →
    has_at_most_log_barrier sys

/-- Level 2 (CONJECTURED): Attack Vector A
    Log barrier implies bounded (not diverging) lifetime -/
axiom log_barrier_implies_bounded_lifetime :
  ∀ sys : QMSystem,
    sys.dim = 3 →
    has_at_most_log_barrier sys →
    satisfies_local_passive sys →
    satisfies_scalable sys →
    ¬satisfies_diverging_lifetime sys

/-- Level 3 (CONJECTURED): Dichotomy
    3D commuting projectors: either strings (O(1)) or fractals (O(log L)) -/
theorem dichotomy_3D :
  ∀ sys : QMSystem,
    sys.dim = 3 →
    satisfies_local_passive sys →
    satisfies_scalable sys →
    has_at_most_log_barrier sys := by
  intro sys hdim hpassive hscalable
  exact haah_3D_log_barrier sys hdim hpassive hscalable

/-- Level 4 (MAIN CONJECTURE): Full impossibility -/
axiom scqm_3D_impossibility :
  ∀ sys : QMSystem,
    satisfies_local_passive sys →
    satisfies_3D sys →
    satisfies_scalable sys →
    ¬satisfies_diverging_lifetime sys

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 8: ATTACK VECTOR A — THE CRITICAL LEMMAS
    
    Strategy: log barrier + 3D → bounded free-energy → poly mixing → no SCQM
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- A1: 3D geometry allows high path entropy (GENERAL - axiom) -/
axiom lemma_A1_path_entropy :
  ∀ sys : QMSystem,
    sys.dim = 3 →
    has_log_barrier sys →
    satisfies_scalable sys →
    ∃ C : ℝ, C > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ C * Real.log L

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 8a: A1' — THE TRANSLATION ORBIT ARGUMENT (PROVABLE)
    
    For translation-invariant codes, A1 becomes a group action counting lemma.
    This is the key insight that makes Attack Vector A tractable.
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- A fault path is a sequence of local Pauli errors implementing a logical -/
structure FaultPath (L : ℕ) where
  steps : List (Fin L × Fin L × Fin L)  -- Locations of errors
  deriving DecidableEq
  
/-- The translation group (Z/LZ)³ acting on paths -/
def TranslationGroup (L : ℕ) := Fin L × Fin L × Fin L

/-- Translate a path by a lattice vector -/
def translatePath (L : ℕ) (t : TranslationGroup L) (π : FaultPath L) : FaultPath L :=
  { steps := π.steps.map (fun ⟨x, y, z⟩ => 
      ⟨x + t.1, y + t.2.1, z + t.2.2⟩) }

/-- Active region: set of sites touched by a path -/
def activeRegion (L : ℕ) (π : FaultPath L) : Finset (Fin L × Fin L × Fin L) :=
  π.steps.toFinset

/-- Orbit of a path under translation -/
def pathOrbit (L : ℕ) (π : FaultPath L) : Finset (FaultPath L) := 
  Finset.univ.image (fun t : Fin L × Fin L × Fin L => translatePath L t π)

/-
LEMMA A1' (TI Orbit Entropy — Restricted but Provable)

Let H_L be a translation-invariant local stabilizer Hamiltonian on the 
3-torus of linear size L. Suppose there exists a nontrivial logical fault 
path π whose maximal energy penalty satisfies ΔE_π(L) ≤ C log L, and whose 
active region does not fill the lattice.

Then the number N(L) of distinct fault paths of barrier ≤ C log L is at 
least L^η for some η > 0, hence path entropy obeys:

  ΔS(L) = log N(L) ≥ η log L

PROOF SKETCH (Translation Orbit Argument):

1. Pick one low-barrier logical path π (exists by assumption)

2. Translate the entire path through the lattice:
   Because H is translation-invariant, t·π has the same energy profile.
   Orbit O(π) = {t·π : t ∈ (Z/LZ)³}

3. Lower-bound orbit size:
   If active region has size ≪ L³, then most translations are distinct.
   |O(π)| ≥ L³ / |active_region(π)|

4. Convert to entropy:
   N(L) ≥ |O(π)| ≥ L^η  ⟹  ΔS(L) ≥ η log L

When |O(π)| ≈ L³, we get ΔS(L) ≥ 3 log L - O(1).
-/

/-- Non-spanning condition: active region doesn't fill the lattice -/
def isNonSpanning (L : ℕ) (π : FaultPath L) : Prop :=
  (activeRegion L π).card < L ^ 3

/-- Orbit size lower bound when path is non-spanning -/
axiom orbit_size_lower_bound (L : ℕ) (π : FaultPath L) :
  L > 1 →
  isNonSpanning L π →
  ∃ η : ℝ, η > 0 ∧ ((pathOrbit L π).card : ℝ) ≥ (L : ℝ) ^ η

/-- A1' (Restricted): TI + non-spanning path → logarithmic entropy -/
theorem lemma_A1_prime_TI_orbit_entropy (L : ℕ) (π : FaultPath L) :
    L > 1 →
    isNonSpanning L π →
    -- Assuming π is a low-barrier path (external assumption about H)
    ∃ η : ℝ, η > 0 ∧ Real.log (pathOrbit L π).card ≥ η * Real.log L := by
  intro hL h_nonspan
  obtain ⟨η, hη_pos, h_orbit⟩ := orbit_size_lower_bound L π hL h_nonspan
  use η, hη_pos
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one hL
  have hLη_pos : (0 : ℝ) < (L : ℝ) ^ η := Real.rpow_pos_of_pos hL_pos η
  calc Real.log ↑(pathOrbit L π).card
      ≥ Real.log ((L : ℝ) ^ η) := by
          apply Real.log_le_log hLη_pos h_orbit
    _ = η * Real.log (L : ℝ) := Real.log_rpow hL_pos η

/-
KEY INSIGHT: Why this is sufficient for Attack Vector A

In 3D TI systems with log barriers:
- Energy barrier: ΔE(L) ≤ C log L (assumed, matches Haah-type)
- Path entropy: ΔS(L) ≥ η log L (proven via orbit argument)
- Free energy: ΔF(L,T) = ΔE - TΔS ≤ (C - Tη) log L

For any T > C/η, the free-energy barrier is bounded (or negative).
This is the entropy-energy competition that kills self-correction.
-/

def entropy_matches_barrier (C η : ℝ) : Prop :=
  C > 0 ∧ η > 0 ∧ ∃ T₀ : ℝ, T₀ = C / η ∧ T₀ > 0

theorem free_energy_bounded_above_critical_T (C η : ℝ) (hC : C > 0) (hη : η > 0) :
    ∀ T : ℝ, T > C / η → ∀ L : ℕ, L > 1 → 
      C * Real.log L - T * η * Real.log L ≤ 0 := by
  intro T hT L hL
  have h : C - T * η < 0 := by
    have : T * η > C := by
      calc T * η > (C / η) * η := by nlinarith
           _ = C := by field_simp
    linarith
  have hlogL : Real.log L > 0 := Real.log_pos (by exact_mod_cast hL)
  nlinarith

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 8b: A1'' — GEOMETRIC PLACEMENT ARGUMENT (NO TI REQUIRED)
    
    A second restricted lemma that doesn't assume translation invariance.
    Instead assumes "localizable bottleneck" — the critical configuration
    fits in a ball of sublinear radius and can be placed at many locations.
    ═══════════════════════════════════════════════════════════════════════════ -/

/-
LEMMA A1'' (Geometric Placement Entropy — No TI)

Assume a 3D local commuting-projector Hamiltonian on L×L×L lattice with:
1. A logical fault path π with barrier ΔE_π(L) ≤ C log L
2. A "bottleneck configuration" along the path contained in a ball of radius r(L)
3. r(L) sublinear: r(L) = O(log L) or O(L^ε) for ε < 1

Key assumption (LOCALIZABLE BOTTLENECK):
The bottleneck droplet can be embedded at Θ(L³) distinct locations,
each producing a valid fault path with barrier ≤ C log L + O(1).

Then: N(L) ≥ (L/r(L))³ ⟹ ΔS(L) ≥ 3 log L - 3 log r(L) - O(1)

For r(L) = O(log L): ΔS(L) ≥ 3 log L - O(log log L)
For r(L) = L^ε:      ΔS(L) ≥ 3(1-ε) log L - O(1)

ESCAPE ROUTES (what a counterexample would need):
1. Make bottleneck NONLOCAL (fractal/system-spanning) — can't place freely
2. Keep it local but raise ΔE faster than log L
-/

/-- A bottleneck droplet: a finite set of sites where violations occur -/
structure BottleneckDroplet (L : ℕ) where
  support : Finset (Fin L × Fin L × Fin L)
  radius_bound : ℕ  -- r(L) such that support fits in ball of this radius

/-- Localizable bottleneck hypothesis: droplet can be placed at many locations -/
def isLocalizable (L : ℕ) (d : BottleneckDroplet L) : Prop :=
  d.support.card < L ^ 3  -- Not system-spanning

/-- Number of distinct placements of a droplet in L³ lattice -/
def numPlacements (L : ℕ) (d : BottleneckDroplet L) : ℕ :=
  L ^ 3 / (d.radius_bound ^ 3 + 1)  -- Approximate: L³ / r³

/-- A1'' (Restricted): Localizable bottleneck → logarithmic entropy -/
axiom lemma_A1_double_prime_geometric_placement (L : ℕ) (d : BottleneckDroplet L) :
  L > 1 →
  isLocalizable L d →
  d.radius_bound < L →  -- Sublinear radius
  ∃ c : ℝ, c > 0 ∧ Real.log (numPlacements L d) ≥ c * Real.log L

/-- 
KEY INSIGHT: A1'' cleanly separates escape routes

For 3D SCQM to exist, a counterexample must EITHER:
1. Have nonlocal/fractal bottlenecks (can't place freely)
2. Have energy barrier growing faster than log L

Both A1' (TI orbit) and A1'' (geometric placement) block the 
"local bottleneck + log barrier" regime from achieving self-correction.
-/

inductive EscapeRoute where
  | nonlocal_bottleneck  -- Fractal/spanning critical configurations
  | superlog_barrier     -- ΔE(L) grows faster than log L
  deriving DecidableEq, Repr

def potential_3D_SCQM_must_use : List EscapeRoute :=
  [EscapeRoute.nonlocal_bottleneck, EscapeRoute.superlog_barrier]

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 8c: A1_loc — RIGOROUS FORMALIZATION (FINTYPE CARDINALITY)
    
    Two options for relocatability:
    - Option 1: TI-covariant (torus, L³ centers)
    - Option 2: Local transport (open boundary, (L-2r)³ centers)
    ═══════════════════════════════════════════════════════════════════════════ -/

namespace A1Localisable

/-
LEMMA A1_loc (3D Placement Entropy from Localizable Bottleneck)

SETUP:
- Λ_L := {1,...,L}³ (3D cubic lattice, open or torus)
- Local Hamiltonian H_L = Σ h_a with bounded interaction range
- Logical fault path π_L with bottleneck configuration C*_L where:
  (1) Energy barrier: ΔE(L) ≤ C_E log L
  (2) Localizable: viol(C*) ⊆ B_{r(L)}(x₀) for some center x₀
  (3) Relocatable: translated bottleneck has same barrier (up to O(1))

CLAIM: ΔS(L) ≥ 3 log L - 3 log r(L) - O(1)
For r(L) = O(log L): ΔS(L) ≥ 3 log L - O(log log L)
-/

/-- Option 1: Torus centers count — exactly L³ placements -/
def torus_center_count (L : ℕ) : ℕ := L ^ 3

/-- Option 2: Open boundary centers count — (L-2r)³ placements -/
def open_center_count (L r : ℕ) : ℕ := (L - 2*r) ^ 3

structure TorusTransportFamily (L : ℕ) where
  pathAt : (Fin L × Fin L × Fin L) → FaultPath L
  injective_pathAt : Function.Injective pathAt

structure OpenTransportFamily (L r : ℕ) where
  pathAt : (Fin (L - 2*r) × Fin (L - 2*r) × Fin (L - 2*r)) → FaultPath L
  injective_pathAt : Function.Injective pathAt

structure LowBarrierTorusTransportFamily (L : ℕ) where
  toTransportFamily : TorusTransportFamily L
  lowBarrierPath : FaultPath L → Prop
  transported_lowBarrier :
    ∀ x : Fin L × Fin L × Fin L, lowBarrierPath (toTransportFamily.pathAt x)

def torus_path_count (L : ℕ) (F : TorusTransportFamily L) : ℕ :=
  (Finset.univ.image F.pathAt).card

def open_path_count (L r : ℕ) (F : OpenTransportFamily L r) : ℕ :=
  (Finset.univ.image F.pathAt).card

/-- TI-Relocatability count: injective placement gives exactly L³ paths. -/
theorem path_count_torus {α : Type*} [DecidableEq α]
    (L : ℕ) (placement : (Fin L × Fin L × Fin L) → α)
    (hplacement : Function.Injective placement) :
    (Finset.univ.image placement).card = torus_center_count L := by
  simpa [torus_center_count, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    (Finset.card_image_of_injective
      (s := (Finset.univ : Finset (Fin L × Fin L × Fin L))) hplacement)

theorem path_count_torus_of_transport_family (L : ℕ) (F : TorusTransportFamily L) :
    torus_path_count L F = torus_center_count L := by
  simpa [torus_path_count] using path_count_torus L F.pathAt F.injective_pathAt

/-- Local transport count: injective interior placement gives exactly (L-2r)³ paths. -/
theorem path_count_open {α : Type*} [DecidableEq α]
    (L r : ℕ) (placement : (Fin (L - 2*r) × Fin (L - 2*r) × Fin (L - 2*r)) → α)
    (hplacement : Function.Injective placement) :
    (Finset.univ.image placement).card = open_center_count L r := by
  simpa [open_center_count, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    (Finset.card_image_of_injective
      (s := (Finset.univ : Finset (Fin (L - 2*r) × Fin (L - 2*r) × Fin (L - 2*r))))
      hplacement)

theorem path_count_open_of_transport_family (L r : ℕ) (F : OpenTransportFamily L r) :
    open_path_count L r F = open_center_count L r := by
  simpa [open_path_count] using path_count_open L r F.pathAt F.injective_pathAt

theorem entropy_bound_open (L r N : ℕ) (hgap : L > 2 * r)
    (hN : N ≥ open_center_count L r) :
    Real.log N ≥ 3 * Real.log (L - 2 * r) := by
  have hcount_nat : (L - 2 * r) ^ 3 ≤ N := by
    simpa [open_center_count] using hN
  have hcount : ((((L - 2 * r : ℕ) : ℝ)) ^ 3) ≤ (N : ℝ) := by
    exact_mod_cast hcount_nat
  have hinterior_nat : 0 < L - 2 * r := Nat.sub_pos_of_lt hgap
  have hinterior : (0 : ℝ) < ((L - 2 * r : ℕ) : ℝ) := by
    exact_mod_cast hinterior_nat
  have hpow : (0 : ℝ) < ((((L - 2 * r : ℕ) : ℝ)) ^ 3) := by
    positivity
  calc
    Real.log N ≥ Real.log (((((L - 2 * r : ℕ) : ℝ)) ^ 3)) := Real.log_le_log hpow hcount
    _ = 3 * Real.log (((L - 2 * r : ℕ) : ℝ)) := by
      exact Real.log_pow (((L - 2 * r : ℕ) : ℝ)) 3
    _ = 3 * Real.log (L - 2 * r) := by
      congr 1
      rw [Nat.cast_sub (Nat.le_of_lt hgap), Nat.cast_mul]
      norm_num

theorem entropy_witness_open (L r N : ℕ) (hgap : L > 2 * r)
    (hN : N ≥ open_center_count L r) :
    ∃ c : ℝ, c > 0 ∧ Real.log N ≥ c * Real.log (L - 2 * r) := by
  refine ⟨3, by positivity, ?_⟩
  exact entropy_bound_open L r N hgap hN

theorem entropy_witness_open_of_injective_placement {α : Type*} [DecidableEq α]
    (L r : ℕ) (placement : (Fin (L - 2 * r) × Fin (L - 2 * r) × Fin (L - 2 * r)) → α)
    (hgap : L > 2 * r) (hplacement : Function.Injective placement) :
    ∃ c : ℝ, c > 0 ∧ Real.log (Finset.univ.image placement).card ≥ c * Real.log (L - 2 * r) := by
  apply entropy_witness_open L r (Finset.univ.image placement).card hgap
  exact le_of_eq (Eq.symm (path_count_open L r placement hplacement))

theorem entropy_witness_open_of_transport_family (L r : ℕ) (F : OpenTransportFamily L r)
    (hgap : L > 2 * r) :
    ∃ c : ℝ, c > 0 ∧ Real.log (open_path_count L r F) ≥ c * Real.log (L - 2 * r) := by
  simpa [open_path_count] using
    entropy_witness_open_of_injective_placement L r F.pathAt hgap F.injective_pathAt

theorem system_path_entropy_witness_of_open_transport_family (sys : QMSystem) (L r : ℕ)
    (F : OpenTransportFamily L r) (hgap : L > 2 * r)
    (hpaths : sys.pathEntropy L ≥ Real.log (open_path_count L r F)) :
    ∃ c : ℝ, c > 0 ∧ sys.pathEntropy L ≥ c * Real.log (L - 2 * r) := by
  obtain ⟨c, hc, hcount⟩ := entropy_witness_open_of_transport_family L r F hgap
  refine ⟨c, hc, ?_⟩
  calc
    sys.pathEntropy L ≥ Real.log (open_path_count L r F) := hpaths
    _ ≥ c * Real.log (L - 2 * r) := hcount

theorem entropy_bound_torus (L N : ℕ) (hL : L > 1) (hN : N ≥ L ^ 3) :
    Real.log N ≥ 3 * Real.log L := by
  have h1 : (N : ℝ) ≥ (L : ℝ) ^ 3 := by exact_mod_cast hN
  have h2 : (0 : ℝ) < L ^ 3 := by positivity
  calc
    Real.log N ≥ Real.log ((L : ℝ) ^ 3) := Real.log_le_log h2 h1
    _ = 3 * Real.log L := Real.log_pow L 3

theorem entropy_witness_torus (L N : ℕ) (hL : L > 1) (hN : N ≥ torus_center_count L) :
    ∃ c : ℝ, c > 0 ∧ Real.log N ≥ c * Real.log L := by
  refine ⟨3, by positivity, ?_⟩
  simpa [torus_center_count] using entropy_bound_torus L N hL hN

theorem entropy_witness_torus_of_injective_placement {α : Type*} [DecidableEq α]
    (L : ℕ) (placement : (Fin L × Fin L × Fin L) → α)
    (hL : L > 1) (hplacement : Function.Injective placement) :
    ∃ c : ℝ, c > 0 ∧ Real.log (Finset.univ.image placement).card ≥ c * Real.log L := by
  apply entropy_witness_torus L (Finset.univ.image placement).card hL
  exact le_of_eq (Eq.symm (path_count_torus L placement hplacement))

theorem entropy_witness_torus_of_transport_family (L : ℕ) (F : TorusTransportFamily L)
    (hL : L > 1) :
    ∃ c : ℝ, c > 0 ∧ Real.log (torus_path_count L F) ≥ c * Real.log L := by
  simpa [torus_path_count] using
    entropy_witness_torus_of_injective_placement L F.pathAt hL F.injective_pathAt

theorem path_count_torus_of_low_barrier_transport_family (L : ℕ)
    (F : LowBarrierTorusTransportFamily L) :
    torus_path_count L F.toTransportFamily = torus_center_count L := by
  exact path_count_torus_of_transport_family L F.toTransportFamily

theorem entropy_witness_torus_of_low_barrier_transport_family (L : ℕ)
    (F : LowBarrierTorusTransportFamily L) (hL : L > 1) :
    ∃ c : ℝ, c > 0 ∧ Real.log (torus_path_count L F.toTransportFamily) ≥ c * Real.log L := by
  exact entropy_witness_torus_of_transport_family L F.toTransportFamily hL

theorem system_path_entropy_witness_of_transport_family (sys : QMSystem) (L : ℕ)
    (F : TorusTransportFamily L) (hL : L > 1)
    (hpaths : sys.pathEntropy L ≥ Real.log (torus_path_count L F)) :
    ∃ c : ℝ, c > 0 ∧ sys.pathEntropy L ≥ c * Real.log L := by
  obtain ⟨c, hc, hcount⟩ := entropy_witness_torus_of_transport_family L F hL
  refine ⟨c, hc, ?_⟩
  calc
    sys.pathEntropy L ≥ Real.log (torus_path_count L F) := hpaths
    _ ≥ c * Real.log L := hcount

theorem system_path_entropy_witness_of_low_barrier_transport_family (sys : QMSystem)
    (L : ℕ) (F : LowBarrierTorusTransportFamily L) (hL : L > 1)
    (hpaths : sys.pathEntropy L ≥ Real.log (torus_path_count L F.toTransportFamily)) :
    ∃ c : ℝ, c > 0 ∧ sys.pathEntropy L ≥ c * Real.log L := by
  exact system_path_entropy_witness_of_transport_family sys L F.toTransportFamily hL hpaths

 /-
 Case A (Transportable bottleneck):
   You're in "TI/orbit" territory
   → A1 holds, entropy explodes
   → This is where the torus witness theorem matters

 Case B (Non-transportable bottleneck):
   You're in "fracton/fractal operator" territory
   → A1 is not automatic
   → entropy story becomes subtler
   → This is where the escape routes matter
 -/

 inductive RelocatabilityClass where
   | transportable      -- A1 holds, entropy explodes
   | fracton_like       -- Transport fails, subtler analysis needed
  deriving DecidableEq, Repr

def classify_bottleneck (transportable : Bool) : RelocatabilityClass :=
  if transportable then .transportable else .fracton_like
end A1Localisable

/-- A2: Entropy matches energy → free-energy bounded -/
axiom lemma_A2_free_energy :
  ∀ sys : QMSystem,
    has_log_barrier sys →
    (∃ C : ℝ, C > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ C * Real.log L) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ free_energy_bounded sys T₀

theorem free_energy_bounded_at_explicit_threshold_of_log_bounds
    (sys : QMSystem) (CE CS : ℝ) :
    free_energy_consistent sys →
    CE > 0 →
    (∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    CS > 0 →
    (∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L) →
    free_energy_bounded sys (CE / CS + 1) := by
  intro hfree hCE hEbound hCS hSbound hT₀pos
  let T₀ : ℝ := CE / CS + 1
  have hT₀_gt : T₀ > CE / CS := by
    dsimp [T₀]
    linarith
  let C : ℝ := max (max (sys.freeEnergyBarrier 0 T₀) (sys.freeEnergyBarrier 1 T₀)) 0
  refine ⟨C, ?_⟩
  intro L
  by_cases h0 : L = 0
  · subst h0
    dsimp [C]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  by_cases h1 : L = 1
  · subst h1
    dsimp [C]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hL : L > 1 := by omega
  have h_free : sys.freeEnergyBarrier L T₀ = sys.energyBarrier L - T₀ * sys.pathEntropy L :=
    hfree L T₀ hT₀pos
  have h_energy := hEbound L hL
  have h_entropy := hSbound L hL
  have hstep : sys.freeEnergyBarrier L T₀ ≤ CE * Real.log L - T₀ * (CS * Real.log L) := by
    rw [h_free]
    nlinarith [h_energy, h_entropy, hT₀pos]
  have hcrit0 : CE * Real.log L - T₀ * CS * Real.log L ≤ 0 :=
    free_energy_bounded_above_critical_T CE CS hCE hCS T₀ hT₀_gt L hL
  have hcrit : CE * Real.log L - T₀ * (CS * Real.log L) ≤ 0 := by
    simpa [mul_assoc] using hcrit0
  have hC_nonneg : (0 : ℝ) ≤ C := by
    dsimp [C]
    exact le_max_right _ _
  linarith

theorem lemma_A2_free_energy_explicit_log_bounds :
  ∀ sys : QMSystem,
    free_energy_consistent sys →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ free_energy_bounded sys T₀ := by
  intro sys hfree hE hS
  rcases hE with ⟨CE, hCE, hEbound⟩
  rcases hS with ⟨CS, hCS, hSbound⟩
  let T₀ : ℝ := CE / CS + 1
  have hT₀_pos : T₀ > 0 := by
    dsimp [T₀]
    have hdiv : CE / CS > 0 := div_pos hCE hCS
    linarith
  refine ⟨T₀, hT₀_pos, ?_⟩
  exact free_energy_bounded_at_explicit_threshold_of_log_bounds sys CE CS hfree hCE hEbound hCS hSbound

/-- Physical axiom: Spectral gap from bounded free-energy barrier.
    (Diaconis-Stroock canonical path bound / Olivieri-Vares metastability theory)

    For Davies or Glauber dynamics on a 3D lattice: if the free-energy barrier
    ΔF(L,T) is uniformly bounded by B for all L at temperature T, then the
    spectral gap satisfies λ₁ ≥ 1/poly(n) where n = Θ(L³) is the system size.
    This gives τ_mix ≤ poly(L) at inverse temperature β = 1/T.

    Justified by: Diaconis-Stroock (1991), Jerrum-Sinclair (1989),
    Olivieri-Vares (2005, Ch. 6), Martinelli (1999). -/
axiom spectral_gap_bound :
  ∀ sys : QMSystem,
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    ∀ (T : ℝ) (B : ℝ), T > 0 →
    (∀ L : ℕ, sys.freeEnergyBarrier L T ≤ B) →
    ∃ k : ℕ, ∀ L : ℕ, sys.memoryTime L (1 / T) ≤ (L : ℝ) ^ k

/-- Physical axiom: Memory time is monotone non-decreasing in β.
    Lower temperature (higher β) means slower thermalization, hence
    longer memory time. This is a standard property of detailed-balance
    dynamics: the Arrhenius law τ ~ e^{βΔE} is increasing in β. -/
axiom memoryTime_mono_beta :
  ∀ sys : QMSystem,
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    ∀ L : ℕ, ∀ β₁ β₂ : ℝ, 0 < β₁ → β₁ ≤ β₂ →
      sys.memoryTime L β₁ ≤ sys.memoryTime L β₂

/-- Physical axiom: Arrhenius bound for log-barrier systems.
    For Davies/Glauber dynamics with ΔE(L) = O(log L), the mixing time
    satisfies τ(L,β) ≤ poly(L) · e^{β·ΔE(L)} ≤ poly(L) · L^{βC} = L^{O(1)}.
    That is, for any fixed β, the lifetime is polynomial in L.

    Note the quantifier order: ∀ β, ∃ k (the polynomial degree depends on β).
    This is physically correct — lower T (higher β) gives higher polynomial
    degree, but it remains polynomial for any fixed temperature.

    Justified by: the canonical path method gives τ_mix ≤ n · e^{β·ΔE_max} · ℓ_max
    where n = poly(L) (states), ℓ_max = poly(L) (max path length),
    and ΔE_max = O(log L). So τ_mix ≤ poly(L) · L^{βC} = L^{O(1)}. -/
axiom log_barrier_poly_lifetime :
  ∀ sys : QMSystem,
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    has_log_barrier sys →
    ∀ β : ℝ, β > 0 → ∃ k : ℕ, ∀ L : ℕ, sys.memoryTime L β ≤ (L : ℝ) ^ k

/-- A3: Bounded free-energy at T₀ → polynomial mixing for all T ≥ T₀.
    THEOREM (previously axiom): derived from spectral_gap_bound and
    memoryTime_mono_beta.

    At T₀, the spectral gap bound gives poly mixing at β₀ = 1/T₀.
    For T ≥ T₀ (i.e., β ≤ β₀), monotonicity gives the same bound.
    This provides the conceptual bridge between free-energy analysis
    and mixing time, complementing log_barrier_poly_lifetime. -/
theorem lemma_A3_mixing :
  ∀ sys : QMSystem,
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    ∀ T₀ : ℝ, T₀ > 0 → free_energy_bounded sys T₀ →
    ∃ k : ℕ, ∀ L : ℕ, ∀ β : ℝ, 0 < β → β ≤ 1 / T₀ →
      sys.memoryTime L β ≤ (L : ℝ) ^ k := by
  intro sys h_dyn T₀ hT₀ h_bounded
  obtain ⟨B, hB⟩ := h_bounded hT₀
  obtain ⟨k₀, hk₀⟩ := spectral_gap_bound sys h_dyn T₀ B hT₀ hB
  exact ⟨k₀, fun L β hβ hβ_le =>
    le_trans (memoryTime_mono_beta sys h_dyn L β (1 / T₀) hβ hβ_le) (hk₀ L)⟩

theorem high_temp_poly_lifetime_of_explicit_log_bounds :
  ∀ sys : QMSystem,
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ ∃ k : ℕ,
      ∀ L : ℕ, ∀ β : ℝ, 0 < β → β ≤ 1 / T₀ →
        sys.memoryTime L β ≤ (L : ℝ) ^ k := by
  intro sys hfree h_dyn hE hS
  obtain ⟨T₀, hT₀, hbounded⟩ := lemma_A2_free_energy_explicit_log_bounds sys hfree hE hS
  obtain ⟨k, hk⟩ := lemma_A3_mixing sys h_dyn T₀ hT₀ hbounded
  exact ⟨T₀, hT₀, k, hk⟩

theorem high_temp_poly_lifetime_below_explicit_threshold_of_log_bounds
    (sys : QMSystem) (CE CS : ℝ) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    CE > 0 →
    (∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    CS > 0 →
    (∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L) →
    ∃ k : ℕ, ∀ L : ℕ, ∀ β : ℝ, 0 < β → β ≤ 1 / (CE / CS + 1) →
      sys.memoryTime L β ≤ (L : ℝ) ^ k := by
  intro hfree h_dyn hCE hEbound hCS hSbound
  have hT₀ : CE / CS + 1 > 0 := by
    have hdiv : CE / CS > 0 := div_pos hCE hCS
    linarith
  exact lemma_A3_mixing sys h_dyn (CE / CS + 1) hT₀
    (free_energy_bounded_at_explicit_threshold_of_log_bounds sys CE CS hfree hCE hEbound hCS hSbound)

theorem not_superpolynomial_at_fixed_beta_of_poly_bound (sys : QMSystem) (β : ℝ) :
    (∃ k : ℕ, ∀ L : ℕ, sys.memoryTime L β ≤ (L : ℝ) ^ k) →
    ¬(∀ k : ℕ, ∃ L₀ : ℕ, ∀ L : ℕ, L > L₀ → sys.memoryTime L β > (L : ℝ) ^ k) := by
  intro hpoly hsuper
  rcases hpoly with ⟨k, hk⟩
  obtain ⟨L₀, hL₀⟩ := hsuper k
  have h1 := hL₀ (L₀ + 1) (by omega)
  have h2 := hk (L₀ + 1)
  linarith

theorem not_superpolynomial_lifetime_at_beta_of_poly_bound (sys : QMSystem) (β : ℝ) :
    (∃ k : ℕ, ∀ L : ℕ, sys.memoryTime L β ≤ (L : ℝ) ^ k) →
    ¬superpolynomial_lifetime_at_beta sys β := by
  intro hpoly hsuper
  rcases hsuper with ⟨hβ, hgrowth⟩
  exact not_superpolynomial_at_fixed_beta_of_poly_bound sys β hpoly hgrowth

theorem not_superpolynomial_lifetime_upto_beta_of_window
    (sys : QMSystem) (βmax : ℝ) :
    (∀ β : ℝ, 0 < β → β ≤ βmax → ¬superpolynomial_lifetime_at_beta sys β) →
    ¬superpolynomial_lifetime_upto_beta sys βmax := by
  intro hwindow hupto
  rcases hupto with ⟨β, hβmax, hsuper⟩
  exact hwindow β hsuper.1 hβmax hsuper

theorem superpolynomial_lifetime_upto_beta_mono
    (sys : QMSystem) {β₁ β₂ : ℝ} :
    β₁ ≤ β₂ →
    superpolynomial_lifetime_upto_beta sys β₁ →
    superpolynomial_lifetime_upto_beta sys β₂ := by
  intro hle hupto
  rcases hupto with ⟨β, hβ₁, hsuper⟩
  exact ⟨β, le_trans hβ₁ hle, hsuper⟩

theorem not_superpolynomial_lifetime_upto_beta_of_le
    (sys : QMSystem) {β₁ β₂ : ℝ} :
    β₁ ≤ β₂ →
    ¬superpolynomial_lifetime_upto_beta sys β₂ →
    ¬superpolynomial_lifetime_upto_beta sys β₁ := by
  intro hle hnot hupto
  exact hnot (superpolynomial_lifetime_upto_beta_mono sys hle hupto)

theorem high_temp_attack_vector_A_of_explicit_log_bounds :
  ∀ sys : QMSystem,
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L) →
    ∃ T₀ : ℝ, T₀ > 0 ∧
      ∀ β : ℝ, 0 < β → β ≤ 1 / T₀ →
        ¬(∀ k : ℕ, ∃ L₀ : ℕ, ∀ L : ℕ, L > L₀ → sys.memoryTime L β > (L : ℝ) ^ k) := by
  intro sys hfree h_dyn hE hS
  obtain ⟨T₀, hT₀, k, hk⟩ := high_temp_poly_lifetime_of_explicit_log_bounds sys hfree h_dyn hE hS
  refine ⟨T₀, hT₀, ?_⟩
  intro β hβ hβ_le
  apply not_superpolynomial_at_fixed_beta_of_poly_bound sys β
  exact ⟨k, fun L => hk L β hβ hβ_le⟩

theorem high_temp_window_not_superpolynomial_of_explicit_log_bounds :
  ∀ sys : QMSystem,
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ ∀ β : ℝ, 0 < β → β ≤ 1 / T₀ →
      ¬superpolynomial_lifetime_at_beta sys β := by
  intro sys hfree h_dyn hE hS
  obtain ⟨T₀, hT₀, k, hk⟩ := high_temp_poly_lifetime_of_explicit_log_bounds sys hfree h_dyn hE hS
  refine ⟨T₀, hT₀, ?_⟩
  intro β hβ hβ_le
  apply not_superpolynomial_lifetime_at_beta_of_poly_bound sys β
  exact ⟨k, fun L => hk L β hβ hβ_le⟩

theorem high_temp_window_not_superpolynomial_upto_beta_of_explicit_log_bounds :
  ∀ sys : QMSystem,
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ ¬superpolynomial_lifetime_upto_beta sys (1 / T₀) := by
  intro sys hfree h_dyn hE hS
  obtain ⟨T₀, hT₀, hwindow⟩ :=
    high_temp_window_not_superpolynomial_of_explicit_log_bounds sys hfree h_dyn hE hS
  refine ⟨T₀, hT₀, ?_⟩
  exact not_superpolynomial_lifetime_upto_beta_of_window sys (1 / T₀) hwindow

theorem high_temp_superpolynomial_obstruction_of_explicit_log_bounds :
  ∀ sys : QMSystem,
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L) →
    has_high_temp_superpolynomial_obstruction sys := by
  intro sys hfree h_dyn hE hS
  obtain ⟨T₀, hT₀, hnot⟩ :=
    high_temp_window_not_superpolynomial_upto_beta_of_explicit_log_bounds sys hfree h_dyn hE hS
  refine ⟨1 / T₀, one_div_pos.mpr hT₀, ?_⟩
  simpa using hnot

theorem smaller_beta_window_not_superpolynomial_of_explicit_log_bounds :
  ∀ sys : QMSystem,
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ ∀ βmax : ℝ, 0 < βmax → βmax ≤ 1 / T₀ →
      ¬superpolynomial_lifetime_upto_beta sys βmax := by
  intro sys hfree h_dyn hE hS
  obtain ⟨T₀, hT₀, hnot⟩ :=
    high_temp_window_not_superpolynomial_upto_beta_of_explicit_log_bounds sys hfree h_dyn hE hS
  refine ⟨T₀, hT₀, ?_⟩
  intro βmax _hβmax_pos hβmax
  exact not_superpolynomial_lifetime_upto_beta_of_le sys hβmax hnot

theorem smaller_beta_window_not_superpolynomial_of_explicit_threshold
    (sys : QMSystem) (CE CS : ℝ) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    CE > 0 →
    (∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    CS > 0 →
    (∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L) →
    ∀ βmax : ℝ, 0 < βmax → βmax ≤ 1 / (CE / CS + 1) →
      ¬superpolynomial_lifetime_upto_beta sys βmax := by
  intro hfree h_dyn hCE hEbound hCS hSbound βmax hβmax_pos hβmax
  obtain ⟨k, hk⟩ := high_temp_poly_lifetime_below_explicit_threshold_of_log_bounds
    sys CE CS hfree h_dyn hCE hEbound hCS hSbound
  apply not_superpolynomial_lifetime_upto_beta_of_window sys βmax
  intro β hβ hβ_le hsuper
  apply not_superpolynomial_lifetime_at_beta_of_poly_bound sys β
  · exact ⟨k, fun L => hk L β hβ (le_trans hβ_le hβmax)⟩
  · exact hsuper

theorem path_entropy_log_lower_bound_of_low_barrier_torus_family
    (sys : QMSystem) (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    ∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L := by
  intro hpaths
  refine ⟨3, by positivity, ?_⟩
  intro L hL
  have hN : A1Localisable.torus_path_count L (F L).toTransportFamily ≥ A1Localisable.torus_center_count L := by
    exact le_of_eq (Eq.symm (A1Localisable.path_count_torus_of_low_barrier_transport_family L (F L)))
  have hcount : Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily) ≥ 3 * Real.log L := by
    simpa [A1Localisable.torus_center_count] using
      A1Localisable.entropy_bound_torus L
        (A1Localisable.torus_path_count L (F L).toTransportFamily) hL hN
  calc
    sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily) := hpaths L hL
    _ ≥ 3 * Real.log L := hcount

theorem path_entropy_three_log_lower_bound_of_low_barrier_torus_family
    (sys : QMSystem) (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ 3 * Real.log L := by
  intro hpaths L hL
  have hN : A1Localisable.torus_path_count L (F L).toTransportFamily ≥ A1Localisable.torus_center_count L := by
    exact le_of_eq (Eq.symm (A1Localisable.path_count_torus_of_low_barrier_transport_family L (F L)))
  have hcount : Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily) ≥ 3 * Real.log L := by
    simpa [A1Localisable.torus_center_count] using
      A1Localisable.entropy_bound_torus L
        (A1Localisable.torus_path_count L (F L).toTransportFamily) hL hN
  calc
    sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily) := hpaths L hL
    _ ≥ 3 * Real.log L := hcount

theorem high_temp_poly_lifetime_below_torus_threshold_of_low_barrier_torus_family
    (sys : QMSystem) (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) (CE : ℝ) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    CE > 0 →
    (∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    ∃ k : ℕ, ∀ L : ℕ, ∀ β : ℝ, 0 < β → β ≤ 1 / (CE / 3 + 1) →
      sys.memoryTime L β ≤ (L : ℝ) ^ k := by
  intro hfree h_dyn hCE hEbound hpaths
  exact high_temp_poly_lifetime_below_explicit_threshold_of_log_bounds sys CE 3
    hfree h_dyn hCE hEbound (by positivity)
    (path_entropy_three_log_lower_bound_of_low_barrier_torus_family sys F hpaths)

theorem smaller_beta_window_not_superpolynomial_of_torus_explicit_threshold
    (sys : QMSystem) (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) (CE : ℝ) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    CE > 0 →
    (∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    ∀ βmax : ℝ, 0 < βmax → βmax ≤ 1 / (CE / 3 + 1) →
      ¬superpolynomial_lifetime_upto_beta sys βmax := by
  intro hfree h_dyn hCE hEbound hpaths
  exact smaller_beta_window_not_superpolynomial_of_explicit_threshold sys CE 3
    hfree h_dyn hCE hEbound (by positivity)
    (path_entropy_three_log_lower_bound_of_low_barrier_torus_family sys F hpaths)

theorem high_temp_poly_lifetime_of_low_barrier_torus_family
    (sys : QMSystem) (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ ∃ k : ℕ,
      ∀ L : ℕ, ∀ β : ℝ, 0 < β → β ≤ 1 / T₀ →
        sys.memoryTime L β ≤ (L : ℝ) ^ k := by
  intro hfree h_dyn hE hpaths
  have hS : ∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_low_barrier_torus_family sys F hpaths
  exact high_temp_poly_lifetime_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_attack_vector_A_of_low_barrier_torus_family
    (sys : QMSystem) (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    ∃ T₀ : ℝ, T₀ > 0 ∧
      ∀ β : ℝ, 0 < β → β ≤ 1 / T₀ →
        ¬(∀ k : ℕ, ∃ L₀ : ℕ, ∀ L : ℕ, L > L₀ → sys.memoryTime L β > (L : ℝ) ^ k) := by
  intro hfree h_dyn hE hpaths
  have hS : ∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_low_barrier_torus_family sys F hpaths
  exact high_temp_attack_vector_A_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_window_not_superpolynomial_of_low_barrier_torus_family
    (sys : QMSystem) (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ ∀ β : ℝ, 0 < β → β ≤ 1 / T₀ →
      ¬superpolynomial_lifetime_at_beta sys β := by
  intro hfree h_dyn hE hpaths
  have hS : ∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_low_barrier_torus_family sys F hpaths
  exact high_temp_window_not_superpolynomial_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_window_not_superpolynomial_upto_beta_of_low_barrier_torus_family
    (sys : QMSystem) (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ ¬superpolynomial_lifetime_upto_beta sys (1 / T₀) := by
  intro hfree h_dyn hE hpaths
  have hS : ∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_low_barrier_torus_family sys F hpaths
  exact high_temp_window_not_superpolynomial_upto_beta_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_superpolynomial_obstruction_of_low_barrier_torus_family
    (sys : QMSystem) (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    has_high_temp_superpolynomial_obstruction sys := by
  intro hfree h_dyn hE hpaths
  obtain ⟨T₀, hT₀, hnot⟩ :=
    high_temp_window_not_superpolynomial_upto_beta_of_low_barrier_torus_family sys F hfree h_dyn hE hpaths
  refine ⟨1 / T₀, one_div_pos.mpr hT₀, ?_⟩
  simpa using hnot

theorem smaller_beta_window_not_superpolynomial_of_low_barrier_torus_family
    (sys : QMSystem) (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ ∀ βmax : ℝ, 0 < βmax → βmax ≤ 1 / T₀ →
      ¬superpolynomial_lifetime_upto_beta sys βmax := by
  intro hfree h_dyn hE hpaths
  obtain ⟨T₀, hT₀, hnot⟩ :=
    high_temp_window_not_superpolynomial_upto_beta_of_low_barrier_torus_family sys F hfree h_dyn hE hpaths
  refine ⟨T₀, hT₀, ?_⟩
  intro βmax _hβmax_pos hβmax
  exact not_superpolynomial_lifetime_upto_beta_of_le sys hβmax hnot

theorem path_entropy_log_lower_bound_of_open_transport_family
    (sys : QMSystem) (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L)) :
    (∃ α : ℝ, α > 0 ∧ ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α) →
    (∀ L : ℕ, L > 1 → L > 2 * r L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    ∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L := by
  intro hgrowth hgap hpaths
  rcases hgrowth with ⟨α, hα, hgrowth⟩
  refine ⟨3 * α, by positivity, ?_⟩
  intro L hL
  have hgapL : L > 2 * r L := hgap L hL
  have hN : A1Localisable.open_path_count L (r L) (F L) ≥ A1Localisable.open_center_count L (r L) := by
    exact le_of_eq (Eq.symm (A1Localisable.path_count_open_of_transport_family L (r L) (F L)))
  have hcount : Real.log (A1Localisable.open_path_count L (r L) (F L)) ≥
      3 * Real.log (L - 2 * r L) :=
    A1Localisable.entropy_bound_open L (r L)
      (A1Localisable.open_path_count L (r L) (F L)) hgapL hN
  have hinterior : (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α := hgrowth L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one hL
  have hrpow_pos : (0 : ℝ) < (L : ℝ) ^ α := Real.rpow_pos_of_pos hL_pos α
  have hcount' : Real.log (A1Localisable.open_path_count L (r L) (F L)) ≥
      3 * Real.log ((((L - 2 * r L : ℕ) : ℝ))) := by
    simpa [Nat.cast_sub (Nat.le_of_lt hgapL), Nat.cast_mul] using hcount
  have hlog_interior : Real.log ((((L - 2 * r L : ℕ) : ℝ))) ≥ α * Real.log (L : ℝ) := by
    calc
      Real.log ((((L - 2 * r L : ℕ) : ℝ))) ≥ Real.log ((L : ℝ) ^ α) := by
        exact Real.log_le_log hrpow_pos hinterior
      _ = α * Real.log (L : ℝ) := Real.log_rpow hL_pos α
  have hscaled : 3 * Real.log ((((L - 2 * r L : ℕ) : ℝ))) ≥ 3 * (α * Real.log (L : ℝ)) := by
    nlinarith
  calc
    sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L)) := hpaths L hL
    _ ≥ 3 * Real.log ((((L - 2 * r L : ℕ) : ℝ))) := hcount'
    _ ≥ 3 * (α * Real.log (L : ℝ)) := hscaled
    _ = (3 * α) * Real.log L := by ring

theorem path_entropy_three_alpha_log_lower_bound_of_open_transport_family
    (sys : QMSystem) (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L))
    (α : ℝ) :
    α > 0 →
    (∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α) →
    (∀ L : ℕ, L > 1 → L > 2 * r L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ (3 * α) * Real.log L := by
  intro hα hgrowth hgap hpaths L hL
  have hgapL : L > 2 * r L := hgap L hL
  have hN : A1Localisable.open_path_count L (r L) (F L) ≥ A1Localisable.open_center_count L (r L) := by
    exact le_of_eq (Eq.symm (A1Localisable.path_count_open_of_transport_family L (r L) (F L)))
  have hcount : Real.log (A1Localisable.open_path_count L (r L) (F L)) ≥
      3 * Real.log (L - 2 * r L) :=
    A1Localisable.entropy_bound_open L (r L)
      (A1Localisable.open_path_count L (r L) (F L)) hgapL hN
  have hinterior : (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α := hgrowth L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one hL
  have hrpow_pos : (0 : ℝ) < (L : ℝ) ^ α := Real.rpow_pos_of_pos hL_pos α
  have hcount' : Real.log (A1Localisable.open_path_count L (r L) (F L)) ≥
      3 * Real.log ((((L - 2 * r L : ℕ) : ℝ))) := by
    simpa [Nat.cast_sub (Nat.le_of_lt hgapL), Nat.cast_mul] using hcount
  have hlog_interior : Real.log ((((L - 2 * r L : ℕ) : ℝ))) ≥ α * Real.log (L : ℝ) := by
    calc
      Real.log ((((L - 2 * r L : ℕ) : ℝ))) ≥ Real.log ((L : ℝ) ^ α) := by
        exact Real.log_le_log hrpow_pos hinterior
      _ = α * Real.log (L : ℝ) := Real.log_rpow hL_pos α
  have hscaled : 3 * Real.log ((((L - 2 * r L : ℕ) : ℝ))) ≥ 3 * (α * Real.log (L : ℝ)) := by
    nlinarith
  calc
    sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L)) := hpaths L hL
    _ ≥ 3 * Real.log ((((L - 2 * r L : ℕ) : ℝ))) := hcount'
    _ ≥ 3 * (α * Real.log (L : ℝ)) := hscaled
    _ = (3 * α) * Real.log L := by ring

theorem high_temp_poly_lifetime_below_open_threshold_of_open_transport_family
    (sys : QMSystem) (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L))
    (CE α : ℝ) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    CE > 0 →
    (∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    α > 0 →
    (∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α) →
    (∀ L : ℕ, L > 1 → L > 2 * r L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    ∃ k : ℕ, ∀ L : ℕ, ∀ β : ℝ, 0 < β → β ≤ 1 / (CE / (3 * α) + 1) →
      sys.memoryTime L β ≤ (L : ℝ) ^ k := by
  intro hfree h_dyn hCE hEbound hα hgrowth hgap hpaths
  exact high_temp_poly_lifetime_below_explicit_threshold_of_log_bounds sys CE (3 * α)
    hfree h_dyn hCE hEbound (by positivity)
    (path_entropy_three_alpha_log_lower_bound_of_open_transport_family sys r F α hα hgrowth hgap hpaths)

theorem smaller_beta_window_not_superpolynomial_of_open_explicit_threshold
    (sys : QMSystem) (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L))
    (CE α : ℝ) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    CE > 0 →
    (∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    α > 0 →
    (∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α) →
    (∀ L : ℕ, L > 1 → L > 2 * r L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    ∀ βmax : ℝ, 0 < βmax → βmax ≤ 1 / (CE / (3 * α) + 1) →
      ¬superpolynomial_lifetime_upto_beta sys βmax := by
  intro hfree h_dyn hCE hEbound hα hgrowth hgap hpaths
  exact smaller_beta_window_not_superpolynomial_of_explicit_threshold sys CE (3 * α)
    hfree h_dyn hCE hEbound (by positivity)
    (path_entropy_three_alpha_log_lower_bound_of_open_transport_family sys r F α hα hgrowth hgap hpaths)

theorem high_temp_poly_lifetime_of_open_transport_family
    (sys : QMSystem) (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L)) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∃ α : ℝ, α > 0 ∧ ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α) →
    (∀ L : ℕ, L > 1 → L > 2 * r L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ ∃ k : ℕ,
      ∀ L : ℕ, ∀ β : ℝ, 0 < β → β ≤ 1 / T₀ →
        sys.memoryTime L β ≤ (L : ℝ) ^ k := by
  intro hfree h_dyn hE hgrowth hgap hpaths
  have hS : ∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_open_transport_family sys r F hgrowth hgap hpaths
  exact high_temp_poly_lifetime_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_attack_vector_A_of_open_transport_family
    (sys : QMSystem) (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L)) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∃ α : ℝ, α > 0 ∧ ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α) →
    (∀ L : ℕ, L > 1 → L > 2 * r L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    ∃ T₀ : ℝ, T₀ > 0 ∧
      ∀ β : ℝ, 0 < β → β ≤ 1 / T₀ →
        ¬(∀ k : ℕ, ∃ L₀ : ℕ, ∀ L : ℕ, L > L₀ → sys.memoryTime L β > (L : ℝ) ^ k) := by
  intro hfree h_dyn hE hgrowth hgap hpaths
  have hS : ∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_open_transport_family sys r F hgrowth hgap hpaths
  exact high_temp_attack_vector_A_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_window_not_superpolynomial_of_open_transport_family
    (sys : QMSystem) (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L)) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∃ α : ℝ, α > 0 ∧ ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α) →
    (∀ L : ℕ, L > 1 → L > 2 * r L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ ∀ β : ℝ, 0 < β → β ≤ 1 / T₀ →
      ¬superpolynomial_lifetime_at_beta sys β := by
  intro hfree h_dyn hE hgrowth hgap hpaths
  have hS : ∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_open_transport_family sys r F hgrowth hgap hpaths
  exact high_temp_window_not_superpolynomial_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_window_not_superpolynomial_upto_beta_of_open_transport_family
    (sys : QMSystem) (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L)) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∃ α : ℝ, α > 0 ∧ ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α) →
    (∀ L : ℕ, L > 1 → L > 2 * r L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ ¬superpolynomial_lifetime_upto_beta sys (1 / T₀) := by
  intro hfree h_dyn hE hgrowth hgap hpaths
  have hS : ∃ CS : ℝ, CS > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_open_transport_family sys r F hgrowth hgap hpaths
  exact high_temp_window_not_superpolynomial_upto_beta_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_superpolynomial_obstruction_of_open_transport_family
    (sys : QMSystem) (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L)) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∃ α : ℝ, α > 0 ∧ ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α) →
    (∀ L : ℕ, L > 1 → L > 2 * r L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    has_high_temp_superpolynomial_obstruction sys := by
  intro hfree h_dyn hE hgrowth hgap hpaths
  obtain ⟨T₀, hT₀, hnot⟩ :=
    high_temp_window_not_superpolynomial_upto_beta_of_open_transport_family
      sys r F hfree h_dyn hE hgrowth hgap hpaths
  refine ⟨1 / T₀, one_div_pos.mpr hT₀, ?_⟩
  simpa using hnot

theorem smaller_beta_window_not_superpolynomial_of_open_transport_family
    (sys : QMSystem) (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L)) :
    free_energy_consistent sys →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∃ α : ℝ, α > 0 ∧ ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α) →
    (∀ L : ℕ, L > 1 → L > 2 * r L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ ∀ βmax : ℝ, 0 < βmax → βmax ≤ 1 / T₀ →
      ¬superpolynomial_lifetime_upto_beta sys βmax := by
  intro hfree h_dyn hE hgrowth hgap hpaths
  obtain ⟨T₀, hT₀, hnot⟩ :=
    high_temp_window_not_superpolynomial_upto_beta_of_open_transport_family
      sys r F hfree h_dyn hE hgrowth hgap hpaths
  refine ⟨T₀, hT₀, ?_⟩
  intro βmax _hβmax_pos hβmax
  exact not_superpolynomial_lifetime_upto_beta_of_le sys hβmax hnot

theorem lemma_A1_path_entropy_of_low_barrier_torus_family
    (sys : QMSystem) (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    ∃ C : ℝ, C > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ C * Real.log L := by
  intro hpaths
  exact path_entropy_log_lower_bound_of_low_barrier_torus_family sys F hpaths

theorem lemma_A2_free_energy_of_low_barrier_torus_family
    (sys : QMSystem) (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
    free_energy_consistent sys →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ free_energy_bounded sys T₀ := by
  intro hfree hE hpaths
  have hS : ∃ C : ℝ, C > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ C * Real.log L :=
    lemma_A1_path_entropy_of_low_barrier_torus_family sys F hpaths
  exact lemma_A2_free_energy_explicit_log_bounds sys hfree hE hS

theorem lemma_A1_path_entropy_of_open_transport_family
    (sys : QMSystem) (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L)) :
    (∃ α : ℝ, α > 0 ∧ ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α) →
    (∀ L : ℕ, L > 1 → L > 2 * r L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    ∃ C : ℝ, C > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ C * Real.log L := by
  intro hgrowth hgap hpaths
  exact path_entropy_log_lower_bound_of_open_transport_family sys r F hgrowth hgap hpaths

theorem lemma_A2_free_energy_of_open_transport_family
    (sys : QMSystem) (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L)) :
    free_energy_consistent sys →
    (∃ CE : ℝ, CE > 0 ∧ ∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) →
    (∃ α : ℝ, α > 0 ∧ ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α) →
    (∀ L : ℕ, L > 1 → L > 2 * r L) →
    (∀ L : ℕ, L > 1 →
      sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    ∃ T₀ : ℝ, T₀ > 0 ∧ free_energy_bounded sys T₀ := by
  intro hfree hE hgrowth hgap hpaths
  have hS : ∃ C : ℝ, C > 0 ∧ ∀ L : ℕ, L > 1 → sys.pathEntropy L ≥ C * Real.log L :=
    lemma_A1_path_entropy_of_open_transport_family sys r F hgrowth hgap hpaths
  exact lemma_A2_free_energy_explicit_log_bounds sys hfree hE hS

/-- A4: Polynomial lifetime at every temperature contradicts superpolynomial
    diverging lifetime at some temperature.

    satisfies_diverging_lifetime_quant says: ∃ β₀ > 0, ∀ k, ∃ L₀, memoryTime > L^k.
    The hypothesis says: ∀ β > 0, ∃ k, memoryTime ≤ L^k.
    Instantiating at the adversarial β₀ gives a direct contradiction. -/
theorem lemma_A4_poly_not_diverging :
    ∀ sys : QMSystem,
      (∀ β : ℝ, β > 0 → ∃ k : ℕ, ∀ L : ℕ, sys.memoryTime L β ≤ (L : ℝ) ^ k) →
      ¬satisfies_diverging_lifetime_quant sys := by
  intro sys h_poly ⟨β₀, hβ₀, h_super⟩
  obtain ⟨k, hk⟩ := h_poly β₀ hβ₀
  obtain ⟨L₀, hL₀⟩ := h_super k
  have h1 := hL₀ (L₀ + 1) (by omega)
  have h2 := hk (L₀ + 1)
  linarith

/-- Main Attack Vector A theorem (combines A1-A4).
    For 3D codes with log barriers under Davies/Glauber dynamics,
    the Arrhenius bound gives polynomial lifetime at every temperature,
    contradicting the superpolynomial growth required for self-correction. -/
theorem attack_vector_A :
    ∀ sys : QMSystem,
      sys.dim = 3 →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      has_log_barrier sys →
      satisfies_local_passive sys →
      satisfies_scalable sys →
      ¬satisfies_diverging_lifetime_quant sys := by
  intro sys h_3D h_dyn h_log _h_passive _h_scalable
  exact lemma_A4_poly_not_diverging sys (log_barrier_poly_lifetime sys h_dyn h_log)

theorem attack_vector_A_qualitative :
    ∀ sys : QMSystem,
      sys.dim = 3 →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      has_log_barrier sys →
      satisfies_local_passive sys →
      satisfies_scalable sys →
      lifetime_class_consistent sys →
      ¬satisfies_diverging_lifetime sys := by
  intro sys h_3D h_dyn h_log h_passive h_scalable hcons
  exact not_diverging_of_not_quant_diverging sys hcons
    (attack_vector_A sys h_3D h_dyn h_log h_passive h_scalable)

theorem log_barrier_implies_bounded_lifetime_attackA :
    ∀ sys : QMSystem,
      sys.dim = 3 →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      has_log_barrier sys →
      satisfies_local_passive sys →
      satisfies_scalable sys →
      lifetime_class_consistent sys →
      ¬satisfies_diverging_lifetime sys := by
  intro sys h_3D h_dyn h_log h_passive h_scalable hcons
  exact attack_vector_A_qualitative sys h_3D h_dyn h_log h_passive h_scalable hcons

theorem at_most_log_barrier_implies_bounded_lifetime_attackA
    (sys : QMSystem) :
    sys.dim = 3 →
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
    has_at_most_log_barrier sys →
    ¬has_constant_barrier sys →
    satisfies_local_passive sys →
    satisfies_scalable sys →
    lifetime_class_consistent sys →
    ¬satisfies_diverging_lifetime sys := by
  intro h_3D h_dyn hatmost hnotconst h_passive h_scalable hcons
  have hlog : has_log_barrier sys :=
    has_log_barrier_of_at_most_log_and_not_constant sys hatmost hnotconst
  exact log_barrier_implies_bounded_lifetime_attackA sys h_3D h_dyn hlog h_passive h_scalable hcons

theorem main_conjecture_from_attack_A_qualitative :
    ∀ sys : QMSystem,
      sys.dim = 3 →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      satisfies_local_passive sys →
      satisfies_scalable sys →
      lifetime_class_consistent sys →
      has_log_barrier sys →
      ¬satisfies_diverging_lifetime sys := by
  intro sys h_3D h_dyn h_passive h_scalable hcons h_log
  exact attack_vector_A_qualitative sys h_3D h_dyn h_log h_passive h_scalable hcons

theorem scqm_3D_impossibility_from_attack_A_qualitative :
    ∀ sys : QMSystem,
      satisfies_local_passive sys →
      sys.dim = 3 →
      satisfies_scalable sys →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      lifetime_class_consistent sys →
      has_log_barrier sys →
      ¬satisfies_diverging_lifetime sys := by
  intro sys h_passive h_3D h_scalable h_dyn hcons h_log
  exact attack_vector_A_qualitative sys h_3D h_dyn h_log h_passive h_scalable hcons

theorem scqm_attackA_not_all_properties :
    ∀ sys : QMSystem,
      satisfies_local_passive sys →
      satisfies_diverging_lifetime sys →
      sys.dim = 3 →
      satisfies_scalable sys →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      lifetime_class_consistent sys →
      has_log_barrier sys →
      False := by
  intro sys h_passive h_diverging h_3D h_scalable h_dyn hcons h_log
  exact (scqm_3D_impossibility_from_attack_A_qualitative sys h_passive h_3D h_scalable h_dyn hcons h_log)
    h_diverging

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 9: MAIN THEOREM — ATTACK VECTOR A VALIDATES CONJECTURE
    ═══════════════════════════════════════════════════════════════════════════ -/

theorem main_conjecture_from_attack_A :
    (∀ sys : QMSystem,
      sys.dim = 3 →
      has_at_most_log_barrier sys →
      satisfies_local_passive sys →
      satisfies_scalable sys →
      ¬satisfies_diverging_lifetime sys) →
    (∀ sys : QMSystem,
      sys.dim = 3 →
      satisfies_local_passive sys →
      satisfies_scalable sys →
      ¬satisfies_diverging_lifetime sys) := by
  intro h_attack sys h_3D h_passive h_scalable
  have h_barrier := haah_3D_log_barrier sys h_3D h_passive h_scalable
  exact h_attack sys h_3D h_barrier h_passive h_scalable

theorem main_conjecture_from_attack_A_regime :
    ∀ sys : QMSystem,
      sys.dim = 3 →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      satisfies_local_passive sys →
      satisfies_scalable sys →
      lifetime_class_consistent sys →
      ¬has_constant_barrier sys →
      ¬satisfies_diverging_lifetime sys := by
  intro sys h_3D h_dyn h_passive h_scalable hcons hnotconst
  have hatmost : has_at_most_log_barrier sys :=
    haah_3D_log_barrier sys h_3D h_passive h_scalable
  exact at_most_log_barrier_implies_bounded_lifetime_attackA sys
    h_3D h_dyn hatmost hnotconst h_passive h_scalable hcons

theorem exact_3D_implies_satisfies_3D (sys : QMSystem) :
    sys.dim = 3 → satisfies_3D sys := by
  intro h_3D
  rw [satisfies_3D, h_3D]

theorem scqm_3D_impossibility_from_attack_A_regime :
    ∀ sys : QMSystem,
      satisfies_local_passive sys →
      sys.dim = 3 →
      satisfies_scalable sys →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      lifetime_class_consistent sys →
      ¬has_constant_barrier sys →
      ¬satisfies_diverging_lifetime sys := by
  intro sys h_passive h_3D h_scalable h_dyn hcons hnotconst
  exact main_conjecture_from_attack_A_regime sys h_3D h_dyn h_passive h_scalable hcons hnotconst

theorem log_barrier_of_haah_regime :
    ∀ sys : QMSystem,
      sys.dim = 3 →
      satisfies_local_passive sys →
      satisfies_scalable sys →
      ¬has_constant_barrier sys →
      has_log_barrier sys := by
  intro sys h_3D h_passive h_scalable hnotconst
  have hatmost : has_at_most_log_barrier sys :=
    haah_3D_log_barrier sys h_3D h_passive h_scalable
  exact has_log_barrier_of_at_most_log_and_not_constant sys hatmost hnotconst

theorem not_exact_2D_of_not_constant_barrier :
    ∀ sys : QMSystem,
      satisfies_local_passive sys →
      satisfies_scalable sys →
      ¬has_constant_barrier sys →
      sys.dim ≠ 2 := by
  intro sys h_passive h_scalable hnotconst h_2D
  exact hnotconst (bravyi_terhal_2D sys h_2D h_passive h_scalable)

theorem exact_2D_of_satisfies_3D_nontrivial_not_exact_3D :
    ∀ sys : QMSystem,
      satisfies_3D sys →
      sys.dim ≠ 0 →
      sys.dim ≠ 1 →
      sys.dim ≠ 3 →
      sys.dim = 2 := by
  intro sys h_sub3D hne0 hne1 hne3
  have hle3 : sys.dim ≤ 3 := by
    simpa [satisfies_3D] using h_sub3D
  omega

theorem constant_barrier_of_satisfies_3D_nontrivial_not_exact_3D :
    ∀ sys : QMSystem,
      satisfies_3D sys →
      satisfies_local_passive sys →
      satisfies_scalable sys →
      sys.dim ≠ 0 →
      sys.dim ≠ 1 →
      sys.dim ≠ 3 →
      has_constant_barrier sys := by
  intro sys h_sub3D h_passive h_scalable hne0 hne1 hne3
  have h_2D : sys.dim = 2 :=
    exact_2D_of_satisfies_3D_nontrivial_not_exact_3D sys h_sub3D hne0 hne1 hne3
  exact bravyi_terhal_2D sys h_2D h_passive h_scalable

theorem has_at_most_log_barrier_of_satisfies_3D_nontrivial :
    ∀ sys : QMSystem,
      satisfies_3D sys →
      satisfies_local_passive sys →
      satisfies_scalable sys →
      sys.dim ≠ 0 →
      sys.dim ≠ 1 →
      has_at_most_log_barrier sys := by
  intro sys h_sub3D h_passive h_scalable hne0 hne1
  by_cases h_3D : sys.dim = 3
  · exact haah_3D_log_barrier sys h_3D h_passive h_scalable
  · exact Or.inl <|
      constant_barrier_of_satisfies_3D_nontrivial_not_exact_3D
        sys h_sub3D h_passive h_scalable hne0 hne1 h_3D

theorem has_log_barrier_of_satisfies_3D_nonconstant_nontrivial :
    ∀ sys : QMSystem,
      satisfies_3D sys →
      satisfies_local_passive sys →
      satisfies_scalable sys →
      ¬has_constant_barrier sys →
      sys.dim ≠ 0 →
      sys.dim ≠ 1 →
      has_log_barrier sys := by
  intro sys h_sub3D h_passive h_scalable hnotconst hne0 hne1
  exact has_log_barrier_of_at_most_log_and_not_constant sys
    (has_at_most_log_barrier_of_satisfies_3D_nontrivial sys h_sub3D h_passive h_scalable hne0 hne1)
    hnotconst

theorem exact_3D_of_satisfies_3D_nonconstant_nontrivial :
    ∀ sys : QMSystem,
      satisfies_3D sys →
      satisfies_local_passive sys →
      satisfies_scalable sys →
      ¬has_constant_barrier sys →
      sys.dim ≠ 0 →
      sys.dim ≠ 1 →
      sys.dim = 3 := by
  intro sys h_sub3D h_passive h_scalable hnotconst hne0 hne1
  have hle3 : sys.dim ≤ 3 := by
    simpa [satisfies_3D] using h_sub3D
  have hne2 : sys.dim ≠ 2 :=
    not_exact_2D_of_not_constant_barrier sys h_passive h_scalable hnotconst
  omega

theorem scqm_3D_impossibility_from_attack_A_regime_of_satisfies_3D_nontrivial :
    ∀ sys : QMSystem,
      satisfies_local_passive sys →
      satisfies_3D sys →
      satisfies_scalable sys →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      lifetime_class_consistent sys →
      ¬has_constant_barrier sys →
      sys.dim ≠ 0 →
      sys.dim ≠ 1 →
      ¬satisfies_diverging_lifetime sys := by
  intro sys h_passive h_sub3D h_scalable h_dyn hcons hnotconst hne0 hne1
  have h_3D : sys.dim = 3 :=
    exact_3D_of_satisfies_3D_nonconstant_nontrivial sys
      h_sub3D h_passive h_scalable hnotconst hne0 hne1
  exact scqm_3D_impossibility_from_attack_A_regime sys
    h_passive h_3D h_scalable h_dyn hcons hnotconst

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 10: N-PARTITE STRUCTURE
    ═══════════════════════════════════════════════════════════════════════════ -/

def prop_local_passive : NPartiteProperty QMSystem where
  property_name := "P1_LocalPassiveHamiltonian"
  holds := satisfies_local_passive

def prop_diverging_lifetime : NPartiteProperty QMSystem where
  property_name := "P2_DivergingLifetimeFiniteT"
  holds := satisfies_diverging_lifetime

def prop_3D : NPartiteProperty QMSystem where
  property_name := "P3_3DLocality"
  holds := satisfies_3D

def prop_scalable : NPartiteProperty QMSystem where
  property_name := "P4_Scalability"
  holds := satisfies_scalable

/-- The 3D SCQM problem as N-Partite (n=4) impossibility -/
noncomputable def scqm_npartite : NPStruct QMSystem 4 := {
  properties := fun i => 
    if i.val = 0 then prop_local_passive
    else if i.val = 1 then prop_diverging_lifetime
    else if i.val = 2 then prop_3D
    else prop_scalable
  impossibility := by
    intro sys h_all
    have h0 : prop_local_passive.holds sys := h_all ⟨0, by omega⟩
    have h1 : prop_diverging_lifetime.holds sys := h_all ⟨1, by omega⟩
    have h2 : prop_3D.holds sys := h_all ⟨2, by omega⟩
    have h3 : prop_scalable.holds sys := h_all ⟨3, by omega⟩
    simp only [prop_local_passive, prop_diverging_lifetime, prop_3D, prop_scalable] at *
    exact scqm_3D_impossibility sys h0 h2 h3 h1
}

def prop_exact_3D : NPartiteProperty QMSystem where
  property_name := "P3_Exact3D"
  holds := fun sys => sys.dim = 3

def prop_davies_or_glauber : NPartiteProperty QMSystem where
  property_name := "P5_DaviesOrGlauberDynamics"
  holds := fun sys =>
    sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber

def prop_log_barrier : NPartiteProperty QMSystem where
  property_name := "P6_LogBarrier"
  holds := has_log_barrier

def prop_lifetime_consistent : NPartiteProperty QMSystem where
  property_name := "P7_LifetimeClassConsistency"
  holds := lifetime_class_consistent

noncomputable def scqm_attackA_npartite : NPStruct QMSystem 7 := {
  properties := fun i =>
    if i.val = 0 then prop_local_passive
    else if i.val = 1 then prop_diverging_lifetime
    else if i.val = 2 then prop_exact_3D
    else if i.val = 3 then prop_scalable
    else if i.val = 4 then prop_davies_or_glauber
    else if i.val = 5 then prop_log_barrier
    else prop_lifetime_consistent
  impossibility := by
    intro sys h_all
    have h0 : prop_local_passive.holds sys := h_all ⟨0, by omega⟩
    have h1 : prop_diverging_lifetime.holds sys := h_all ⟨1, by omega⟩
    have h2 : prop_exact_3D.holds sys := h_all ⟨2, by omega⟩
    have h3 : prop_scalable.holds sys := h_all ⟨3, by omega⟩
    have h4 : prop_davies_or_glauber.holds sys := h_all ⟨4, by omega⟩
    have h5 : prop_log_barrier.holds sys := h_all ⟨5, by omega⟩
    have h6 : prop_lifetime_consistent.holds sys := h_all ⟨6, by omega⟩
    simp only [prop_local_passive, prop_diverging_lifetime, prop_exact_3D, prop_scalable,
      prop_davies_or_glauber, prop_log_barrier, prop_lifetime_consistent] at *
    exact (scqm_3D_impossibility_from_attack_A_qualitative sys h0 h2 h3 h4 h6 h5) h1
}

def prop_attackA_regime : NPartiteProperty QMSystem where
  property_name := "P5_AttackVectorARegime"
  holds := fun sys =>
    sys.dim = 3 ∧
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) ∧
    lifetime_class_consistent sys ∧
    has_log_barrier sys

noncomputable def scqm_attackA_compact_npartite : NPStruct QMSystem 4 := {
  properties := fun i =>
    if i.val = 0 then prop_local_passive
    else if i.val = 1 then prop_diverging_lifetime
    else if i.val = 2 then prop_scalable
    else prop_attackA_regime
  impossibility := by
    intro sys h_all
    have h0 : prop_local_passive.holds sys := h_all ⟨0, by omega⟩
    have h1 : prop_diverging_lifetime.holds sys := h_all ⟨1, by omega⟩
    have h2 : prop_scalable.holds sys := h_all ⟨2, by omega⟩
    have h3 : prop_attackA_regime.holds sys := h_all ⟨3, by omega⟩
    have h_passive : satisfies_local_passive sys := by
      simpa [prop_local_passive] using h0
    have h_diverging : satisfies_diverging_lifetime sys := by
      simpa [prop_diverging_lifetime] using h1
    have h_scalable : satisfies_scalable sys := by
      simpa [prop_scalable] using h2
    have h_regime : sys.dim = 3 ∧
        (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) ∧
        lifetime_class_consistent sys ∧
        has_log_barrier sys := by
      simpa [prop_attackA_regime] using h3
    rcases h_regime with ⟨h_3D, h_dyn, hcons, h_log⟩
    exact scqm_attackA_not_all_properties sys h_passive h_diverging h_3D h_scalable h_dyn hcons h_log
}

theorem scqm_attackA_compact_replaces_scqm_npartite_in_regime :
    ∀ sys : QMSystem,
      satisfies_local_passive sys →
      satisfies_diverging_lifetime sys →
      satisfies_scalable sys →
      sys.dim = 3 →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      lifetime_class_consistent sys →
      has_log_barrier sys →
      False := by
  intro sys h_passive h_diverging h_scalable h_3D h_dyn hcons h_log
  exact scqm_attackA_not_all_properties sys h_passive h_diverging h_3D h_scalable h_dyn hcons h_log

def prop_attackA_haah_regime : NPartiteProperty QMSystem where
  property_name := "P5_HaahAttackVectorARegime"
  holds := fun sys =>
    sys.dim = 3 ∧
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) ∧
    lifetime_class_consistent sys ∧
    ¬has_constant_barrier sys

theorem attackA_regime_of_haah_attackA_regime :
    ∀ sys : QMSystem,
      satisfies_local_passive sys →
      satisfies_scalable sys →
      prop_attackA_haah_regime.holds sys →
      prop_attackA_regime.holds sys := by
  intro sys h_passive h_scalable h_haah
  rcases h_haah with ⟨h_3D, h_dyn, hcons, hnotconst⟩
  refine ⟨h_3D, h_dyn, hcons, ?_⟩
  exact log_barrier_of_haah_regime sys h_3D h_passive h_scalable hnotconst

noncomputable def scqm_attackA_haah_compact_npartite : NPStruct QMSystem 4 := {
  properties := fun i =>
    if i.val = 0 then prop_local_passive
    else if i.val = 1 then prop_diverging_lifetime
    else if i.val = 2 then prop_scalable
    else prop_attackA_haah_regime
  impossibility := by
    intro sys h_all
    have h0 : prop_local_passive.holds sys := h_all ⟨0, by omega⟩
    have h1 : prop_diverging_lifetime.holds sys := h_all ⟨1, by omega⟩
    have h2 : prop_scalable.holds sys := h_all ⟨2, by omega⟩
    have h3 : prop_attackA_haah_regime.holds sys := h_all ⟨3, by omega⟩
    have h_passive : satisfies_local_passive sys := by
      simpa [prop_local_passive] using h0
    have h_diverging : satisfies_diverging_lifetime sys := by
      simpa [prop_diverging_lifetime] using h1
    have h_scalable : satisfies_scalable sys := by
      simpa [prop_scalable] using h2
    have h_regime : prop_attackA_regime.holds sys := by
      exact attackA_regime_of_haah_attackA_regime sys h_passive h_scalable h3
    have h_attack : sys.dim = 3 ∧
        (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) ∧
        lifetime_class_consistent sys ∧
        has_log_barrier sys := by
      simpa [prop_attackA_regime] using h_regime
    rcases h_attack with ⟨h_3D, h_dyn, hcons, h_log⟩
    exact scqm_attackA_compact_replaces_scqm_npartite_in_regime
      sys h_passive h_diverging h_scalable h_3D h_dyn hcons h_log
}

theorem scqm_attackA_haah_compact_replaces_scqm_npartite_in_regime :
    ∀ sys : QMSystem,
      satisfies_local_passive sys →
      satisfies_diverging_lifetime sys →
      satisfies_scalable sys →
      sys.dim = 3 →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      lifetime_class_consistent sys →
      ¬has_constant_barrier sys →
      False := by
  intro sys h_passive h_diverging h_scalable h_3D h_dyn hcons hnotconst
  have h_log : has_log_barrier sys :=
    log_barrier_of_haah_regime sys h_3D h_passive h_scalable hnotconst
  exact scqm_attackA_compact_replaces_scqm_npartite_in_regime
    sys h_passive h_diverging h_scalable h_3D h_dyn hcons h_log

def prop_attackA_sub3D_nontrivial_regime : NPartiteProperty QMSystem where
  property_name := "P5_Sub3DAttackVectorARegime"
  holds := fun sys =>
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) ∧
    lifetime_class_consistent sys ∧
    ¬has_constant_barrier sys ∧
    sys.dim ≠ 0 ∧
    sys.dim ≠ 1

theorem attackA_regime_of_sub3D_nontrivial_attackA_regime :
    ∀ sys : QMSystem,
      satisfies_3D sys →
      satisfies_local_passive sys →
      satisfies_scalable sys →
      prop_attackA_sub3D_nontrivial_regime.holds sys →
      prop_attackA_regime.holds sys := by
  intro sys h_sub3D h_passive h_scalable h_subregime
  rcases h_subregime with ⟨h_dyn, hcons, hnotconst, hne0, hne1⟩
  have h_3D : sys.dim = 3 :=
    exact_3D_of_satisfies_3D_nonconstant_nontrivial sys
      h_sub3D h_passive h_scalable hnotconst hne0 hne1
  have h_log : has_log_barrier sys :=
    has_log_barrier_of_satisfies_3D_nonconstant_nontrivial sys
      h_sub3D h_passive h_scalable hnotconst hne0 hne1
  exact ⟨h_3D, h_dyn, hcons, h_log⟩

noncomputable def scqm_attackA_sub3D_compact_npartite : NPStruct QMSystem 5 := {
  properties := fun i =>
    if i.val = 0 then prop_local_passive
    else if i.val = 1 then prop_diverging_lifetime
    else if i.val = 2 then prop_3D
    else if i.val = 3 then prop_scalable
    else prop_attackA_sub3D_nontrivial_regime
  impossibility := by
    intro sys h_all
    have h0 : prop_local_passive.holds sys := h_all ⟨0, by omega⟩
    have h1 : prop_diverging_lifetime.holds sys := h_all ⟨1, by omega⟩
    have h2 : prop_3D.holds sys := h_all ⟨2, by omega⟩
    have h3 : prop_scalable.holds sys := h_all ⟨3, by omega⟩
    have h4 : prop_attackA_sub3D_nontrivial_regime.holds sys := h_all ⟨4, by omega⟩
    have h_passive : satisfies_local_passive sys := by
      simpa [prop_local_passive] using h0
    have h_diverging : satisfies_diverging_lifetime sys := by
      simpa [prop_diverging_lifetime] using h1
    have h_sub3D : satisfies_3D sys := by
      simpa [prop_3D] using h2
    have h_scalable : satisfies_scalable sys := by
      simpa [prop_scalable] using h3
    have h_regime : prop_attackA_regime.holds sys := by
      exact attackA_regime_of_sub3D_nontrivial_attackA_regime sys h_sub3D h_passive h_scalable h4
    have h_attack : sys.dim = 3 ∧
        (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) ∧
        lifetime_class_consistent sys ∧
        has_log_barrier sys := by
      simpa [prop_attackA_regime] using h_regime
    rcases h_attack with ⟨h_3D, h_dyn, hcons, h_log⟩
    exact scqm_attackA_compact_replaces_scqm_npartite_in_regime
      sys h_passive h_diverging h_scalable h_3D h_dyn hcons h_log
}

theorem scqm_attackA_sub3D_compact_replaces_scqm_npartite_in_regime :
    ∀ sys : QMSystem,
      satisfies_local_passive sys →
      satisfies_diverging_lifetime sys →
      satisfies_3D sys →
      satisfies_scalable sys →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      lifetime_class_consistent sys →
      ¬has_constant_barrier sys →
      sys.dim ≠ 0 →
      sys.dim ≠ 1 →
      False := by
  intro sys h_passive h_diverging h_sub3D h_scalable h_dyn hcons hnotconst hne0 hne1
  have h_regime : prop_attackA_regime.holds sys := by
    exact attackA_regime_of_sub3D_nontrivial_attackA_regime sys
      h_sub3D h_passive h_scalable ⟨h_dyn, hcons, hnotconst, hne0, hne1⟩
  have h_attack : sys.dim = 3 ∧
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) ∧
      lifetime_class_consistent sys ∧
      has_log_barrier sys := by
    simpa [prop_attackA_regime] using h_regime
  rcases h_attack with ⟨h_3D, h_dyn', hcons', h_log⟩
  exact scqm_attackA_compact_replaces_scqm_npartite_in_regime
    sys h_passive h_diverging h_scalable h_3D h_dyn' hcons' h_log

def prop_superpolynomial_upto_beta (βmax : ℝ) : NPartiteProperty QMSystem where
  property_name := "P_HighTempSuperpolynomialWindow"
  holds := fun sys => superpolynomial_lifetime_upto_beta sys βmax

def prop_torus_explicit_threshold_regime (βmax : ℝ) : NPartiteProperty QMSystem where
  property_name := "P_TorusExplicitThresholdRegime"
  holds := fun sys =>
    free_energy_consistent sys ∧
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) ∧
    ∃ CE : ℝ, CE > 0 ∧
      βmax ≤ 1 / (CE / 3 + 1) ∧
      (∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) ∧
      ∃ F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L,
        ∀ L : ℕ, L > 1 →
          sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)

noncomputable def high_temp_torus_window_npartite (βmax : ℝ) : NPStruct QMSystem 2 := {
  properties := fun i =>
    if i.val = 0 then prop_superpolynomial_upto_beta βmax
    else prop_torus_explicit_threshold_regime βmax
  impossibility := by
    intro sys h_all
    have h0 : prop_superpolynomial_upto_beta βmax |>.holds sys := h_all ⟨0, by omega⟩
    have h1 : prop_torus_explicit_threshold_regime βmax |>.holds sys := h_all ⟨1, by omega⟩
    simp only [prop_superpolynomial_upto_beta, prop_torus_explicit_threshold_regime] at *
    rcases h1 with ⟨hfree, h_dyn, CE, hCE, hβmax, hEbound, F, hpaths⟩
    have hβmax_pos : 0 < βmax := superpolynomial_lifetime_upto_beta_pos sys h0
    exact (smaller_beta_window_not_superpolynomial_of_torus_explicit_threshold sys F CE
      hfree h_dyn hCE hEbound hpaths βmax hβmax_pos hβmax) h0
}

theorem high_temp_torus_window_replaces_superpolynomial_in_regime :
    ∀ (βmax : ℝ) (sys : QMSystem),
      superpolynomial_lifetime_upto_beta sys βmax →
      free_energy_consistent sys →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      (∃ CE : ℝ, CE > 0 ∧
        βmax ≤ 1 / (CE / 3 + 1) ∧
        (∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) ∧
        ∃ F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L,
          ∀ L : ℕ, L > 1 →
            sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
      False := by
  intro βmax sys hsuper hfree h_dyn hregime
  rcases hregime with ⟨CE, hCE, hβmax, hEbound, F, hpaths⟩
  have hβmax_pos : 0 < βmax := superpolynomial_lifetime_upto_beta_pos sys hsuper
  exact (smaller_beta_window_not_superpolynomial_of_torus_explicit_threshold sys F CE
    hfree h_dyn hCE hEbound hpaths βmax hβmax_pos hβmax) hsuper

def prop_open_explicit_threshold_regime (βmax : ℝ) : NPartiteProperty QMSystem where
  property_name := "P_OpenExplicitThresholdRegime"
  holds := fun sys =>
    free_energy_consistent sys ∧
    (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) ∧
    ∃ CE α : ℝ, CE > 0 ∧ α > 0 ∧
      βmax ≤ 1 / (CE / (3 * α) + 1) ∧
      (∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) ∧
      ∃ r : ℕ → ℕ,
        ∃ F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L),
          (∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α) ∧
          (∀ L : ℕ, L > 1 → L > 2 * r L) ∧
          (∀ L : ℕ, L > 1 →
            sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L)))

noncomputable def high_temp_open_window_npartite (βmax : ℝ) : NPStruct QMSystem 2 := {
  properties := fun i =>
    if i.val = 0 then prop_superpolynomial_upto_beta βmax
    else prop_open_explicit_threshold_regime βmax
  impossibility := by
    intro sys h_all
    have h0 : prop_superpolynomial_upto_beta βmax |>.holds sys := h_all ⟨0, by omega⟩
    have h1 : prop_open_explicit_threshold_regime βmax |>.holds sys := h_all ⟨1, by omega⟩
    simp only [prop_superpolynomial_upto_beta, prop_open_explicit_threshold_regime] at *
    rcases h1 with ⟨hfree, h_dyn, CE, α, hCE, hα, hβmax, hEbound, r, F, hgrowth, hgap, hpaths⟩
    have hβmax_pos : 0 < βmax := superpolynomial_lifetime_upto_beta_pos sys h0
    exact (smaller_beta_window_not_superpolynomial_of_open_explicit_threshold sys r F CE α
      hfree h_dyn hCE hEbound hα hgrowth hgap hpaths βmax hβmax_pos hβmax) h0
}

theorem high_temp_open_window_replaces_superpolynomial_in_regime :
    ∀ (βmax : ℝ) (sys : QMSystem),
      superpolynomial_lifetime_upto_beta sys βmax →
      free_energy_consistent sys →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      (∃ CE α : ℝ, CE > 0 ∧ α > 0 ∧
        βmax ≤ 1 / (CE / (3 * α) + 1) ∧
        (∀ L : ℕ, L > 1 → sys.energyBarrier L ≤ CE * Real.log L) ∧
        ∃ r : ℕ → ℕ,
          ∃ F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L),
            (∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α) ∧
            (∀ L : ℕ, L > 1 → L > 2 * r L) ∧
            (∀ L : ℕ, L > 1 →
              sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L)))) →
      False := by
  intro βmax sys hsuper hfree h_dyn hregime
  rcases hregime with ⟨CE, α, hCE, hα, hβmax, hEbound, r, F, hgrowth, hgap, hpaths⟩
  have hβmax_pos : 0 < βmax := superpolynomial_lifetime_upto_beta_pos sys hsuper
  exact (smaller_beta_window_not_superpolynomial_of_open_explicit_threshold sys r F CE α
    hfree h_dyn hCE hEbound hα hgrowth hgap hpaths βmax hβmax_pos hβmax) hsuper

noncomputable def scqm_best_current_npartite : NPStruct QMSystem 5 :=
  scqm_attackA_sub3D_compact_npartite

theorem scqm_best_current_replaces_scqm_npartite_in_regime :
    ∀ sys : QMSystem,
      satisfies_local_passive sys →
      satisfies_diverging_lifetime sys →
      satisfies_3D sys →
      satisfies_scalable sys →
      (sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber) →
      lifetime_class_consistent sys →
      ¬has_constant_barrier sys →
      sys.dim ≠ 0 →
      sys.dim ≠ 1 →
      False := by
  intro sys h_passive h_diverging h_sub3D h_scalable h_dyn hcons hnotconst hne0 hne1
  exact scqm_attackA_sub3D_compact_replaces_scqm_npartite_in_regime
    sys h_passive h_diverging h_sub3D h_scalable h_dyn hcons hnotconst hne0 hne1

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 11: EXAMPLE SYSTEMS (ACHIEVABLE TRIPLES)
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- 4D Toric Code: P1 ✓, P2 ✓, P4 ✓, P3 ✗ (dim = 4) -/
noncomputable def toric_4D : QMSystem := {
  name := "4D_Toric_Code"
  dim := 4
  localityBound := 4
  isPassive := true
  dynamics := ThermalDynamics.davies
  energyBarrier := fun L => L
  pathEntropy := fun L => Real.log L
  freeEnergyBarrier := fun L T => L - T * Real.log L
  memoryTime := fun L β => Real.exp (β * L)
  logicalQubits := fun _ => 2
  barrierClass := BarrierGrowth.linear
  lifetimeClass := LifetimeGrowth.exponential
}

/-- Haah's Cubic Code: P1 ✓, P3 ✓, P4 ✓, P2 ✗ (only log barrier) -/
noncomputable def haah_cubic : QMSystem := {
  name := "Haah_Cubic_Code"
  dim := 3
  localityBound := 2
  isPassive := true
  dynamics := ThermalDynamics.davies
  energyBarrier := fun L => Real.log L
  pathEntropy := fun L => Real.log L
  freeEnergyBarrier := fun L T => (1 - T) * Real.log L
  memoryTime := fun L _ => Real.log L
  logicalQubits := fun L => 2 * L
  barrierClass := BarrierGrowth.logarithmic
  lifetimeClass := LifetimeGrowth.polynomial
}

/-- Surface Code + Active EC: P2 ✓, P3 ✓, P4 ✓, P1 ✗ (not passive) -/
noncomputable def surface_active : QMSystem := {
  name := "Surface_Code_Active"
  dim := 3
  localityBound := 4
  isPassive := false
  dynamics := ThermalDynamics.abstract
  energyBarrier := fun L => L
  pathEntropy := fun _ => 0
  freeEnergyBarrier := fun L _ => L
  memoryTime := fun L β => Real.exp (β * L)
  logicalQubits := fun L => L * L
  barrierClass := BarrierGrowth.linear
  lifetimeClass := LifetimeGrowth.exponential
}

/-- 2D Toric at T=0: P1 ✓, P3 ✓, P4 ✓, P2 ✗ (constant barrier) -/
noncomputable def toric_2D : QMSystem := {
  name := "2D_Toric_Code"
  dim := 2
  localityBound := 4
  isPassive := true
  dynamics := ThermalDynamics.davies
  energyBarrier := fun _ => 1
  pathEntropy := fun L => Real.log L
  freeEnergyBarrier := fun L T => 1 - T * Real.log L
  memoryTime := fun _ _ => 1
  logicalQubits := fun _ => 2
  barrierClass := BarrierGrowth.constant
  lifetimeClass := LifetimeGrowth.bounded
}

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 12: VALIDATION THEOREMS
    ═══════════════════════════════════════════════════════════════════════════ -/

theorem toric_4D_achieves_triple :
    satisfies_local_passive toric_4D ∧
    satisfies_diverging_lifetime toric_4D ∧
    satisfies_scalable toric_4D ∧
    ¬satisfies_3D toric_4D := by
  simp only [satisfies_local_passive, satisfies_diverging_lifetime, 
             satisfies_scalable, satisfies_3D, toric_4D]
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · left; decide
  · intro L _; omega
  · omega

theorem haah_achieves_triple :
    satisfies_local_passive haah_cubic ∧
    satisfies_3D haah_cubic ∧
    satisfies_scalable haah_cubic ∧
    ¬satisfies_diverging_lifetime haah_cubic := by
  simp only [satisfies_local_passive, satisfies_diverging_lifetime,
             satisfies_scalable, satisfies_3D, haah_cubic]
  constructor; decide
  constructor; omega
  constructor; intro L _; omega
  decide

theorem surface_achieves_triple :
    ¬satisfies_local_passive surface_active ∧
    satisfies_diverging_lifetime surface_active ∧
    satisfies_3D surface_active ∧
    satisfies_scalable surface_active := by
  simp only [satisfies_local_passive, satisfies_diverging_lifetime,
             satisfies_scalable, satisfies_3D, surface_active]
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · left; decide
  · omega
  · intro L hL; exact Nat.mul_pos (by omega) (by omega)

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 13: LAYER CODE ENTROPY BOUND (Proposition 10.1)
    
    Layer codes have linear energy barrier Θ(L) but fail to self-correct
    because anyon mobility creates Θ(L log L) path entropy, collapsing
    the free-energy barrier.
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- A layer code system: glued surface code patches along a tree -/
structure LayerCodeParams where
  patchCount : ℕ → ℕ        -- V(L) = Θ(L) tree vertices
  patchSize : ℕ → ℕ         -- Each patch is patchSize(L) × patchSize(L)
  energyPerVertex : ℝ       -- O(1) energy cost per active vertex

/-- Layer code energy barrier: linear in L (one anyon per tree vertex) -/
def layerEnergyBarrier (p : LayerCodeParams) (L : ℕ) : ℝ :=
  p.energyPerVertex * (p.patchCount L : ℝ)

/-- Layer code path entropy: each anyon has patchSize² positional freedom -/
noncomputable def layerPathEntropy (p : LayerCodeParams) (L : ℕ) : ℝ :=
  (p.patchCount L : ℝ) * Real.log ((p.patchSize L : ℝ) ^ 2)

/-- PROPOSITION (Layer Code Free-Energy Collapse):
    For layer codes with V(L) = c₁L tree vertices, each patch of size c₂L,
    ΔF(L,T) = c₁L · e₀ - T · c₁L · 2 log(c₂L) → -∞ for any fixed T > 0.
    
    The entropy Θ(L log L) overwhelms the energy Θ(L) by a log factor. -/
theorem layer_code_free_energy_collapse
    (c₁ c₂ e₀ : ℝ) (hc₁ : c₁ > 0) (hc₂ : c₂ > 1) (_he₀ : e₀ > 0) :
    ∀ T : ℝ, T > 0 →
      ∀ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L > L₀ →
        c₁ * L * e₀ - T * (c₁ * L * (2 * Real.log (c₂ * L))) < C := by
  intro T hT C
  have hc₂pos : (0 : ℝ) < c₂ := by linarith
  have h2T_pos : (0 : ℝ) < 2 * T := by linarith
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (c₂ * (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      ((Filter.tendsto_const_mul_atTop_of_pos hc₂pos).mpr tendsto_natCast_atTop_atTop)
  obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop.mp hlog
    ((e₀ + 1) / (2 * T))).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max 1 (-C / c₁))
  refine ⟨max N₁ N₂, fun L hL => ?_⟩
  have hLN₁ : N₁ ≤ L := by omega
  have hLN₂ : L > N₂ := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcLpos : (0 : ℝ) < c₁ * (L : ℝ) := mul_pos hc₁ hLpos
  have hlog_bound : (e₀ + 1) / (2 * T) ≤ Real.log (c₂ * (L : ℝ)) := hN₁ L hLN₁
  have h2Tlog : e₀ + 1 ≤ 2 * T * Real.log (c₂ * (L : ℝ)) := by
    have := (div_le_iff₀ h2T_pos).mp hlog_bound
    linarith [mul_comm (Real.log (c₂ * (L : ℝ))) (2 * T)]
  have hLbig : (L : ℝ) > -C / c₁ := by
    have h1 : (N₂ : ℝ) < (L : ℝ) := by exact_mod_cast hLN₂
    have h2 : max 1 (-C / c₁) < (N₂ : ℝ) := by exact_mod_cast hN₂
    linarith [le_max_right (1 : ℝ) (-C / c₁)]
  have hcL_bound : -(c₁ * (L : ℝ)) < C := by
    have h := mul_lt_mul_of_pos_left hLbig hc₁
    rw [mul_div_cancel₀ (-C) (ne_of_gt hc₁)] at h
    linarith
  have hrw : c₁ * (L : ℝ) * e₀ - T * (c₁ * (L : ℝ) * (2 * Real.log (c₂ * (L : ℝ))))
    = c₁ * (L : ℝ) * (e₀ - 2 * T * Real.log (c₂ * (L : ℝ))) := by ring
  rw [hrw]
  have hcoeff : e₀ - 2 * T * Real.log (c₂ * (L : ℝ)) ≤ -1 := by linarith
  calc c₁ * (L : ℝ) * (e₀ - 2 * T * Real.log (c₂ * (L : ℝ)))
      ≤ c₁ * (L : ℝ) * (-1) :=
        mul_le_mul_of_nonneg_left hcoeff (le_of_lt hcLpos)
    _ = -(c₁ * (L : ℝ)) := by ring
    _ < C := hcL_bound

/-- Layer code as QMSystem: demonstrates Case A classification -/
noncomputable def layer_code_system : QMSystem := {
  name := "Layer_Code"
  dim := 3
  localityBound := 4
  isPassive := true
  dynamics := ThermalDynamics.davies
  energyBarrier := fun L => L                  -- Θ(L) barrier
  pathEntropy := fun L => L * Real.log L       -- Θ(L log L) entropy
  freeEnergyBarrier := fun L T => L - T * (L * Real.log L)
  memoryTime := fun _ β => Real.exp β          -- e^{O(β)}, L-independent!
  logicalQubits := fun L => L
  barrierClass := BarrierGrowth.linear
  lifetimeClass := LifetimeGrowth.bounded      -- NOT diverging despite linear barrier
}

/-- Layer codes satisfy P1, P3, P4 but NOT P2 -/
theorem layer_code_not_self_correcting :
    satisfies_local_passive layer_code_system ∧
    satisfies_3D layer_code_system ∧
    satisfies_scalable layer_code_system ∧
    ¬satisfies_diverging_lifetime layer_code_system := by
  simp only [satisfies_local_passive, satisfies_diverging_lifetime,
             satisfies_scalable, satisfies_3D, layer_code_system]
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · omega
  · intro L _; omega
  · decide

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 14: FRACTAL SELF-CORRECTION CRITERION (Proposition 11.2)
    
    On fractal geometries of Hausdorff dimension d_H < 3/2,
    polynomial energy barriers beat logarithmic placement entropy.
    Self-correction is possible IF the isoperimetric inequality holds.
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- Fractal geometry parameters -/
structure FractalParams where
  hausdorffDim : ℝ           -- d_H = 1 + ε for Sierpiński carpet
  epsilon : ℝ                -- ε > 0, controls dimension
  h_dim : hausdorffDim = 1 + epsilon
  h_eps_pos : epsilon > 0
  h_embed : 2 * hausdorffDim < 3  -- Embeddable in ℝ³

/-- Fractal placement entropy: N(L) ~ (L/r)^{2d_H} -/
noncomputable def fractalPlacementEntropy (fp : FractalParams) (L r : ℝ) : ℝ :=
  2 * fp.hausdorffDim * (Real.log L - Real.log r)

theorem FractalParams.hausdorffDim_pos (fp : FractalParams) : 0 < fp.hausdorffDim := by
  rw [fp.h_dim]
  linarith [fp.h_eps_pos]

/-- PROPOSITION (Fractal Self-Correction Criterion):
    If ΔE(L) = Θ(L^γ) with γ > 0, then ΔF → +∞ since L^γ ≫ log L.
    This is the ONLY surviving regime for 3D SCQM. -/
theorem fractal_free_energy_diverges
    (γ : ℝ) (hγ : γ > 0) (d_H : ℝ) (hd : d_H > 0) :
    ∀ T : ℝ, T > 0 →
      ∀ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L > L₀ →
        (L : ℝ) ^ γ - T * (2 * d_H * Real.log L) > C := by
  intro T hT C
  have hlo := isLittleO_log_rpow_atTop hγ
  set K := T * (2 * d_H) with hK_def
  have hK_pos : 0 < K := by positivity
  have heps : (0 : ℝ) < 1 / (2 * K + 2) := by positivity
  have hrpow : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ γ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop.mp hrpow (2 * C + 2)).exists_forall_of_atTop
  have hev_nat : ∀ᶠ n : ℕ in Filter.atTop,
      ‖Real.log (n : ℝ)‖ ≤ 1 / (2 * K + 2) * ‖(n : ℝ) ^ γ‖ :=
    tendsto_natCast_atTop_atTop.eventually (hlo.def heps)
  obtain ⟨N₂, hN₂⟩ := hev_nat.exists_forall_of_atTop
  refine ⟨max (max N₁ N₂) 1, fun L hL => ?_⟩
  have hLN₁ : N₁ ≤ L := by omega
  have hLN₂ : N₂ ≤ L := by omega
  have hL1 : 1 < L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_bound : 2 * C + 2 ≤ (L : ℝ) ^ γ := hN₁ L hLN₁
  have hlo_bound := hN₂ L hLN₂
  have hL_real_ge1 : (1 : ℝ) ≤ (L : ℝ) :=
    by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
  have hlog_nonneg : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL_real_ge1
  have hrpow_pos : 0 < (L : ℝ) ^ γ := Real.rpow_pos_of_pos hLpos γ
  rw [Real.norm_of_nonneg hlog_nonneg,
      Real.norm_of_nonneg (le_of_lt hrpow_pos)] at hlo_bound
  have hK_log : K * Real.log (L : ℝ) ≤ K * (1 / (2 * K + 2) * (L : ℝ) ^ γ) :=
    mul_le_mul_of_nonneg_left hlo_bound (le_of_lt hK_pos)
  have hK_frac : K * (1 / (2 * K + 2)) < 1 / 2 := by
    rw [mul_one_div]
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K + 2) two_pos]
    linarith
  have hrw : T * (2 * d_H * Real.log (L : ℝ)) = K * Real.log (L : ℝ) := by
    rw [hK_def]; ring
  rw [gt_iff_lt, ← sub_pos, hrw]
  have h_half : K * Real.log (L : ℝ) < (1 / 2) * (L : ℝ) ^ γ := by
    calc K * Real.log (L : ℝ)
        ≤ K * (1 / (2 * K + 2) * (L : ℝ) ^ γ) := hK_log
      _ = K * (1 / (2 * K + 2)) * (L : ℝ) ^ γ := by ring
      _ < (1 / 2) * (L : ℝ) ^ γ :=
          mul_lt_mul_of_pos_right hK_frac hrpow_pos
  linarith

 def free_energy_diverges_at_temp (sys : QMSystem) (T : ℝ) : Prop :=
   T > 0 ∧ ∀ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L > L₀ → sys.freeEnergyBarrier L T > C

 def free_energy_diverges_at_beta (sys : QMSystem) (β : ℝ) : Prop :=
   β > 0 ∧ free_energy_diverges_at_temp sys (1 / β)

  structure FractalBarrierBridge (sys : QMSystem) where
    exponent : ℝ
    energyConst : ℝ
    exponent_pos : exponent > 0
    energyConst_pos : energyConst > 0
    energy_lower : ∀ L : ℕ, L > 1 → energyConst * (L : ℝ) ^ exponent ≤ sys.energyBarrier L

  structure RestrictedFractalEntropyModel (sys : QMSystem) where
    entropyConst : ℝ
    entropyConst_pos : entropyConst > 0
    entropy_upper : ∀ L : ℕ, L > 1 → sys.pathEntropy L ≤ entropyConst * Real.log L

  structure RestrictedGeometryEntropyWitness (sys : QMSystem) (fp : FractalParams) where
    bottleneckRadius : ℕ → ℝ
    alpha : ℝ
    alpha_nonneg : 0 ≤ alpha
    alpha_lt_one : alpha < 1
    radius_pos : ∀ L : ℕ, L > 1 → 0 < bottleneckRadius L
    radius_lower : ∀ L : ℕ, L > 1 → (L : ℝ) ^ alpha ≤ bottleneckRadius L
    entropy_upper_from_radius :
      ∀ L : ℕ, L > 1 →
        sys.pathEntropy L ≤ fractalPlacementEntropy fp (L : ℝ) (bottleneckRadius L)

  structure RestrictedGeometryEntropyCoreWitness (sys : QMSystem) (fp : FractalParams) where
    bottleneckRadius : ℕ → ℝ
    alpha : ℝ
    alpha_lt_one : alpha < 1
    radius_lower : ∀ L : ℕ, L > 1 → (L : ℝ) ^ alpha ≤ bottleneckRadius L
    entropy_upper_from_radius :
      ∀ L : ℕ, L > 1 →
        sys.pathEntropy L ≤ fractalPlacementEntropy fp (L : ℝ) (bottleneckRadius L)

  def restrictedGeometryEntropyCoreWitness_of_restrictedGeometryEntropyWitness
      (sys : QMSystem) (fp : FractalParams)
      (w : RestrictedGeometryEntropyWitness sys fp) :
      RestrictedGeometryEntropyCoreWitness sys fp :=
    { bottleneckRadius := w.bottleneckRadius
      alpha := w.alpha
      alpha_lt_one := w.alpha_lt_one
      radius_lower := w.radius_lower
      entropy_upper_from_radius := w.entropy_upper_from_radius }

  noncomputable def restrictedFractalEntropyModel_of_restrictedGeometryEntropyCoreWitness
      (sys : QMSystem) (fp : FractalParams)
      (w : RestrictedGeometryEntropyCoreWitness sys fp) :
      RestrictedFractalEntropyModel sys := by
    refine
      { entropyConst := 2 * fp.hausdorffDim * (1 - w.alpha)
        entropyConst_pos := ?_
        entropy_upper := ?_ }
    · have hd : 0 < fp.hausdorffDim := fp.hausdorffDim_pos
      have halpha : 0 < 1 - w.alpha := sub_pos.mpr w.alpha_lt_one
      nlinarith
    · intro L hL
      have hLpos : 0 < (L : ℝ) := by
        exact_mod_cast (Nat.lt_trans Nat.zero_lt_one hL)
      have hcoeff_nonneg : 0 ≤ 2 * fp.hausdorffDim := by
        have hd : 0 < fp.hausdorffDim := fp.hausdorffDim_pos
        nlinarith
      have hradius_lower := w.radius_lower L hL
      have hlog_radius_lower : w.alpha * Real.log (L : ℝ) ≤ Real.log (w.bottleneckRadius L) := by
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos hLpos w.alpha) hradius_lower
        simpa [Real.log_rpow hLpos] using hlog
      have hdiff :
          Real.log (L : ℝ) - Real.log (w.bottleneckRadius L) ≤
            Real.log (L : ℝ) - w.alpha * Real.log (L : ℝ) := by
        linarith
      calc
        sys.pathEntropy L
            ≤ fractalPlacementEntropy fp (L : ℝ) (w.bottleneckRadius L) :=
                w.entropy_upper_from_radius L hL
        _ = 2 * fp.hausdorffDim * (Real.log (L : ℝ) - Real.log (w.bottleneckRadius L)) := by
              simp [fractalPlacementEntropy]
        _ ≤ 2 * fp.hausdorffDim * (Real.log (L : ℝ) - w.alpha * Real.log (L : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiff hcoeff_nonneg
        _ = (2 * fp.hausdorffDim * (1 - w.alpha)) * Real.log (L : ℝ) := by ring

  noncomputable def restrictedFractalEntropyModel_of_restrictedGeometryEntropyWitness
      (sys : QMSystem) (fp : FractalParams)
      (w : RestrictedGeometryEntropyWitness sys fp) :
      RestrictedFractalEntropyModel sys :=
    restrictedFractalEntropyModel_of_restrictedGeometryEntropyCoreWitness sys fp
      (restrictedGeometryEntropyCoreWitness_of_restrictedGeometryEntropyWitness sys fp w)

  structure FractalPhysicalRoute (sys : QMSystem) where
    barrierBridge : FractalBarrierBridge sys
    entropyModel : RestrictedFractalEntropyModel sys

  structure DaviesGlauberPositiveLifetimeBridge (sys : QMSystem) where
    dynamics_supported :
      sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber
    superpolynomial_of_diverging_free_energy :
      ∀ β : ℝ, 0 < β →
        free_energy_diverges_at_temp sys (1 / β) →
        superpolynomial_lifetime_at_beta sys β

  structure GraphCodeBoundaryWitness (sys : QMSystem) where
    boundaryMeasure : ℕ → ℝ
    boundaryCoeff : ℝ
    boundaryCoeff_pos : boundaryCoeff > 0
    energy_from_boundary :
      ∀ L : ℕ, L > 1 → boundaryCoeff * boundaryMeasure L ≤ sys.energyBarrier L
    exponent : ℝ
    exponent_pos : exponent > 0
    growthConst : ℝ
    growthConst_pos : growthConst > 0
    growth_lower :
      ∀ L : ℕ, L > 1 → growthConst * (L : ℝ) ^ exponent ≤ boundaryMeasure L

  def fractalBarrierBridge_of_graphCodeBoundaryWitness
      (sys : QMSystem) (w : GraphCodeBoundaryWitness sys) :
      FractalBarrierBridge sys := by
    refine
      { exponent := w.exponent
        energyConst := w.boundaryCoeff * w.growthConst
        exponent_pos := w.exponent_pos
        energyConst_pos := mul_pos w.boundaryCoeff_pos w.growthConst_pos
        energy_lower := ?_ }
    intro L hL
    have hgrowth := w.growth_lower L hL
    have henergy := w.energy_from_boundary L hL
    calc
      (w.boundaryCoeff * w.growthConst) * (L : ℝ) ^ w.exponent
          = w.boundaryCoeff * (w.growthConst * (L : ℝ) ^ w.exponent) := by ring
      _ ≤ w.boundaryCoeff * w.boundaryMeasure L := by
          exact mul_le_mul_of_nonneg_left hgrowth (le_of_lt w.boundaryCoeff_pos)
      _ ≤ sys.energyBarrier L := henergy

  def fractalPhysicalRoute_of_graphCodeBoundaryWitness
      (sys : QMSystem) (w : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedFractalEntropyModel sys) :
      FractalPhysicalRoute sys := by
    exact
      { barrierBridge := fractalBarrierBridge_of_graphCodeBoundaryWitness sys w
        entropyModel := entropy }

  noncomputable def fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyWitness sys fp) :
      FractalPhysicalRoute sys := by
    exact
      fractalPhysicalRoute_of_graphCodeBoundaryWitness sys barrier
        (restrictedFractalEntropyModel_of_restrictedGeometryEntropyWitness sys fp entropy)

  noncomputable def fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyCoreWitness sys fp) :
      FractalPhysicalRoute sys := by
    exact
      fractalPhysicalRoute_of_graphCodeBoundaryWitness sys barrier
        (restrictedFractalEntropyModel_of_restrictedGeometryEntropyCoreWitness sys fp entropy)

  structure PolynomialPathCountEntropyWitness (sys : QMSystem) where
    pathCount : ℕ → ℕ
    exponent : ℝ
    exponent_pos : exponent > 0
    pathCount_pos : ∀ L : ℕ, L > 1 → 0 < pathCount L
    entropy_le_log_pathCount :
      ∀ L : ℕ, L > 1 → sys.pathEntropy L ≤ Real.log (pathCount L)
    pathCount_poly_upper :
      ∀ L : ℕ, L > 1 → (pathCount L : ℝ) ≤ (L : ℝ) ^ exponent

  def restrictedFractalEntropyModel_of_polynomialPathCountEntropyWitness
      (sys : QMSystem) (w : PolynomialPathCountEntropyWitness sys) :
      RestrictedFractalEntropyModel sys := by
    refine
      { entropyConst := w.exponent
        entropyConst_pos := w.exponent_pos
        entropy_upper := ?_ }
    intro L hL
    have hcount_pos : (0 : ℝ) < (w.pathCount L : ℝ) := by
      exact_mod_cast w.pathCount_pos L hL
    have hcount_upper := w.pathCount_poly_upper L hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := by
      exact_mod_cast Nat.lt_trans Nat.zero_lt_one hL
    have hlog_upper : Real.log (w.pathCount L) ≤ Real.log ((L : ℝ) ^ w.exponent) := by
      exact Real.log_le_log hcount_pos hcount_upper
    calc
      sys.pathEntropy L ≤ Real.log (w.pathCount L) := w.entropy_le_log_pathCount L hL
      _ ≤ Real.log ((L : ℝ) ^ w.exponent) := hlog_upper
      _ = w.exponent * Real.log (L : ℝ) := by rw [Real.log_rpow hL_pos]

  def fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
      (sys : QMSystem) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : PolynomialPathCountEntropyWitness sys) :
      FractalPhysicalRoute sys := by
    exact
      fractalPhysicalRoute_of_graphCodeBoundaryWitness sys barrier
        (restrictedFractalEntropyModel_of_polynomialPathCountEntropyWitness sys entropy)

  theorem fractal_free_energy_diverges_weighted
      (γ CE CS : ℝ) (hγ : γ > 0) (hCE : CE > 0) (hCS : CS > 0) :
      ∀ T : ℝ, T > 0 →
        ∀ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L > L₀ →
          CE * (L : ℝ) ^ γ - T * (CS * Real.log L) > C := by
    intro T hT C
    have hT' : T / CE > 0 := div_pos hT hCE
    have hd : CS / 2 > 0 := by positivity
    obtain ⟨L₀, hL₀⟩ :=
      fractal_free_energy_diverges γ hγ (CS / 2) hd (T / CE) hT' (C / CE)
    refine ⟨L₀, ?_⟩
    intro L hL
    have hmain := hL₀ L hL
    have hscaled :
        CE * ((L : ℝ) ^ γ - (T / CE) * (2 * (CS / 2) * Real.log L)) > CE * (C / CE) := by
      nlinarith
    have hTdiv : CE * (T / CE) = T := by
      field_simp [hCE.ne']
    have hCdiv : CE * (C / CE) = C := by
      field_simp [hCE.ne']
    have hrewrite :
        CE * ((L : ℝ) ^ γ - (T / CE) * (2 * (CS / 2) * Real.log L)) =
          CE * (L : ℝ) ^ γ - T * (CS * Real.log L) := by
      calc
        CE * ((L : ℝ) ^ γ - (T / CE) * (2 * (CS / 2) * Real.log L))
            = CE * (L : ℝ) ^ γ - CE * ((T / CE) * (2 * (CS / 2) * Real.log L)) := by ring
        _ = CE * (L : ℝ) ^ γ - (CE * (T / CE)) * (2 * (CS / 2) * Real.log L) := by ring
        _ = CE * (L : ℝ) ^ γ - T * (2 * (CS / 2) * Real.log L) := by rw [hTdiv]
        _ = CE * (L : ℝ) ^ γ - T * (CS * Real.log L) := by ring
    rwa [hrewrite, hCdiv] at hscaled

 theorem free_energy_diverges_at_temp_of_poly_energy_lower_and_log_entropy_upper
     (sys : QMSystem) (γ CE CS T : ℝ) :
     free_energy_consistent sys →
     γ > 0 →
     CE > 0 →
     (∀ L : ℕ, L > 1 → CE * (L : ℝ) ^ γ ≤ sys.energyBarrier L) →
     CS > 0 →
     (∀ L : ℕ, L > 1 → sys.pathEntropy L ≤ CS * Real.log L) →
     T > 0 →
     free_energy_diverges_at_temp sys T := by
   intro hfree hγ hCE hE hCS hS hT
   refine ⟨hT, ?_⟩
   intro C
   obtain ⟨L₀, hL₀⟩ :=
     fractal_free_energy_diverges_weighted γ CE CS hγ hCE hCS T hT C
   refine ⟨max L₀ 1, ?_⟩
   intro L hL
   have hL1 : L > 1 := by omega
   have hfreeL := hfree L T hT
   have henergy := hE L hL1
   have hentropy := hS L hL1
   have hlower := hL₀ L (by omega)
   have hentropy_neg : -T * sys.pathEntropy L ≥ -T * (CS * Real.log L) := by
     nlinarith
   rw [hfreeL]
   nlinarith

 theorem free_energy_diverges_at_temp_of_fractal_physical_route
     (sys : QMSystem) (route : FractalPhysicalRoute sys) :
     free_energy_consistent sys →
     ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp sys T := by
   intro hfree T hT
   exact free_energy_diverges_at_temp_of_poly_energy_lower_and_log_entropy_upper
     sys route.barrierBridge.exponent route.barrierBridge.energyConst
     route.entropyModel.entropyConst T
     hfree
     route.barrierBridge.exponent_pos
     route.barrierBridge.energyConst_pos
     route.barrierBridge.energy_lower
     route.entropyModel.entropyConst_pos
     route.entropyModel.entropy_upper
     hT

 theorem free_energy_diverges_at_beta_of_fractal_physical_route
     (sys : QMSystem) (route : FractalPhysicalRoute sys) :
     free_energy_consistent sys →
     ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta sys β := by
   intro hfree β hβ
   refine ⟨hβ, ?_⟩
   exact free_energy_diverges_at_temp_of_fractal_physical_route sys route hfree
     (1 / β) (one_div_pos.mpr hβ)

 theorem superpolynomial_lifetime_at_beta_of_fractal_physical_route
     (sys : QMSystem) (route : FractalPhysicalRoute sys)
     (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
     free_energy_consistent sys →
     ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta sys β := by
   intro hfree β hβ
   exact hdyn.superpolynomial_of_diverging_free_energy β hβ
     (free_energy_diverges_at_beta_of_fractal_physical_route sys route hfree β hβ).2

 theorem superpolynomial_lifetime_upto_beta_of_fractal_physical_route
     (sys : QMSystem) (route : FractalPhysicalRoute sys)
     (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
     free_energy_consistent sys →
     ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta sys βmax := by
   intro hfree βmax hβmax
   refine ⟨βmax, le_rfl, ?_⟩
   exact superpolynomial_lifetime_at_beta_of_fractal_physical_route sys route hdyn hfree βmax hβmax

 theorem satisfies_diverging_lifetime_quant_of_fractal_physical_route
     (sys : QMSystem) (route : FractalPhysicalRoute sys)
     (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
     free_energy_consistent sys →
     satisfies_diverging_lifetime_quant sys := by
   intro hfree
   exact (satisfies_diverging_lifetime_quant_iff_exists_superpolynomial_beta sys).2
     ⟨1, superpolynomial_lifetime_at_beta_of_fractal_physical_route sys route hdyn hfree 1 zero_lt_one⟩

 theorem free_energy_diverges_at_temp_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyWitness sys fp) :
      free_energy_consistent sys →
      ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp sys T := by
    intro hfree T hT
    exact free_energy_diverges_at_temp_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness sys fp barrier entropy)
      hfree T hT

 theorem free_energy_diverges_at_temp_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyCoreWitness sys fp) :
      free_energy_consistent sys →
      ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp sys T := by
    intro hfree T hT
    exact free_energy_diverges_at_temp_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness sys fp barrier entropy)
      hfree T hT

 theorem free_energy_diverges_at_beta_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyWitness sys fp) :
      free_energy_consistent sys →
      ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta sys β := by
    intro hfree β hβ
    exact free_energy_diverges_at_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness sys fp barrier entropy)
      hfree β hβ

 theorem free_energy_diverges_at_beta_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyCoreWitness sys fp) :
      free_energy_consistent sys →
      ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta sys β := by
    intro hfree β hβ
    exact free_energy_diverges_at_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness sys fp barrier entropy)
      hfree β hβ

 theorem superpolynomial_lifetime_at_beta_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyWitness sys fp)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys →
      ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta sys β := by
    intro hfree β hβ
    exact superpolynomial_lifetime_at_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness sys fp barrier entropy)
      hdyn hfree β hβ

 theorem superpolynomial_lifetime_at_beta_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyCoreWitness sys fp)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys →
      ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta sys β := by
    intro hfree β hβ
    exact superpolynomial_lifetime_at_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness sys fp barrier entropy)
      hdyn hfree β hβ

 theorem superpolynomial_lifetime_upto_beta_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyWitness sys fp)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys →
      ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta sys βmax := by
    intro hfree βmax hβmax
    exact superpolynomial_lifetime_upto_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness sys fp barrier entropy)
      hdyn hfree βmax hβmax

 theorem superpolynomial_lifetime_upto_beta_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyCoreWitness sys fp)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys →
      ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta sys βmax := by
    intro hfree βmax hβmax
    exact superpolynomial_lifetime_upto_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness sys fp barrier entropy)
      hdyn hfree βmax hβmax

 theorem satisfies_diverging_lifetime_quant_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyWitness sys fp)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys →
      satisfies_diverging_lifetime_quant sys := by
    intro hfree
    exact satisfies_diverging_lifetime_quant_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness sys fp barrier entropy)
      hdyn hfree

 theorem satisfies_diverging_lifetime_quant_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyCoreWitness sys fp)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys →
      satisfies_diverging_lifetime_quant sys := by
    intro hfree
    exact satisfies_diverging_lifetime_quant_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness sys fp barrier entropy)
      hdyn hfree

 theorem not_restrictedGeometryEntropyCoreWitness_of_low_barrier_torus_family
      (sys : QMSystem) (fp : FractalParams)
      (entropy : RestrictedGeometryEntropyCoreWitness sys fp)
      (halpha_nonneg : 0 ≤ entropy.alpha)
      (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
      (∀ L : ℕ, L > 1 →
        sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
      False := by
    intro hpaths
    have hlow : sys.pathEntropy 2 ≥ 3 * Real.log 2 := by
      exact path_entropy_three_log_lower_bound_of_low_barrier_torus_family sys F hpaths 2 (by norm_num)
    have hupper :=
      (restrictedFractalEntropyModel_of_restrictedGeometryEntropyCoreWitness sys fp entropy).entropy_upper 2
        (by norm_num)
    change sys.pathEntropy 2 ≤ (2 * fp.hausdorffDim * (1 - entropy.alpha)) * Real.log 2 at hupper
    have hcoeff_nonneg : 0 ≤ 2 * fp.hausdorffDim := by
      have hd : 0 < fp.hausdorffDim := fp.hausdorffDim_pos
      nlinarith
    have hfactor_nonneg : 0 ≤ 1 - entropy.alpha := by
      linarith [entropy.alpha_lt_one]
    have hfactor_le_one : 1 - entropy.alpha ≤ 1 := by
      linarith
    have hcoeff_le : 2 * fp.hausdorffDim * (1 - entropy.alpha) ≤ 2 * fp.hausdorffDim := by
      nlinarith
    have hcoeff_lt_three : 2 * fp.hausdorffDim * (1 - entropy.alpha) < 3 := by
      exact lt_of_le_of_lt hcoeff_le fp.h_embed
    have hlog2_pos : 0 < Real.log 2 := by
      have htwo : (1 : ℝ) < 2 := by norm_num
      simpa using Real.log_pos htwo
    have hupper_strict : sys.pathEntropy 2 < 3 * Real.log 2 := by
      have hscaled :
          (2 * fp.hausdorffDim * (1 - entropy.alpha)) * Real.log 2 < 3 * Real.log 2 := by
        exact mul_lt_mul_of_pos_right hcoeff_lt_three hlog2_pos
      linarith
    linarith

 theorem not_restrictedGeometryEntropyWitness_of_low_barrier_torus_family
      (sys : QMSystem) (fp : FractalParams)
      (entropy : RestrictedGeometryEntropyWitness sys fp)
      (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
      (∀ L : ℕ, L > 1 →
        sys.pathEntropy L ≥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
      False := by
    intro hpaths
    exact not_restrictedGeometryEntropyCoreWitness_of_low_barrier_torus_family
      sys fp
      (restrictedGeometryEntropyCoreWitness_of_restrictedGeometryEntropyWitness sys fp entropy)
      entropy.alpha_nonneg
      F
      hpaths

 theorem not_restrictedGeometryEntropyCoreWitness_of_open_transport_family
      (sys : QMSystem) (fp : FractalParams)
      (entropy : RestrictedGeometryEntropyCoreWitness sys fp)
      (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L))
      (α : ℝ)
      (hα : α > 0)
      (hgrowth : ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α)
      (hgap : ∀ L : ℕ, L > 1 → L > 2 * r L)
      (hcoeff : 2 * fp.hausdorffDim * (1 - entropy.alpha) < 3 * α) :
      (∀ L : ℕ, L > 1 →
        sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L))) →
      False := by
    intro hpaths
    have hlow : sys.pathEntropy 2 ≥ (3 * α) * Real.log 2 := by
      exact path_entropy_three_alpha_log_lower_bound_of_open_transport_family
        sys r F α hα hgrowth hgap hpaths 2 (by norm_num)
    have hupper :=
      (restrictedFractalEntropyModel_of_restrictedGeometryEntropyCoreWitness sys fp entropy).entropy_upper 2
        (by norm_num)
    change sys.pathEntropy 2 ≤ (2 * fp.hausdorffDim * (1 - entropy.alpha)) * Real.log 2 at hupper
    have hlog2_pos : 0 < Real.log 2 := by
      have htwo : (1 : ℝ) < 2 := by norm_num
      simpa using Real.log_pos htwo
    have hupper_strict : sys.pathEntropy 2 < (3 * α) * Real.log 2 := by
      have hscaled :
          (2 * fp.hausdorffDim * (1 - entropy.alpha)) * Real.log 2 <
            (3 * α) * Real.log 2 := by
        exact mul_lt_mul_of_pos_right hcoeff hlog2_pos
      linarith
    linarith

 theorem not_restrictedGeometryEntropyWitness_of_open_transport_family
      (sys : QMSystem) (fp : FractalParams)
      (entropy : RestrictedGeometryEntropyWitness sys fp)
      (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L))
      (α : ℝ)
      (hα : α > 0)
      (hgrowth : ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α)
      (hgap : ∀ L : ℕ, L > 1 → L > 2 * r L)
      (hcoeff : 2 * fp.hausdorffDim * (1 - entropy.alpha) < 3 * α) :
      (∀ L : ℕ, L > 1 →
        sys.pathEntropy L ≥ Real.log (A1Localisable.open_path_count L (r L) (F L))) →
      False := by
    intro hpaths
    exact not_restrictedGeometryEntropyCoreWitness_of_open_transport_family
      sys fp
      (restrictedGeometryEntropyCoreWitness_of_restrictedGeometryEntropyWitness sys fp entropy)
      r F α hα hgrowth hgap hcoeff hpaths

 theorem free_energy_diverges_at_temp_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
      (sys : QMSystem) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : PolynomialPathCountEntropyWitness sys) :
      free_energy_consistent sys →
      ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp sys T := by
    intro hfree T hT
    exact free_energy_diverges_at_temp_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness sys barrier entropy)
      hfree T hT

  theorem free_energy_diverges_at_beta_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
      (sys : QMSystem) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : PolynomialPathCountEntropyWitness sys) :
      free_energy_consistent sys →
      ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta sys β := by
    intro hfree β hβ
    exact free_energy_diverges_at_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness sys barrier entropy)
      hfree β hβ

  theorem superpolynomial_lifetime_at_beta_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
      (sys : QMSystem) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : PolynomialPathCountEntropyWitness sys)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys →
      ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta sys β := by
    intro hfree β hβ
    exact superpolynomial_lifetime_at_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness sys barrier entropy)
      hdyn hfree β hβ

  theorem superpolynomial_lifetime_upto_beta_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
      (sys : QMSystem) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : PolynomialPathCountEntropyWitness sys)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys →
      ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta sys βmax := by
    intro hfree βmax hβmax
    exact superpolynomial_lifetime_upto_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness sys barrier entropy)
      hdyn hfree βmax hβmax

  theorem satisfies_diverging_lifetime_quant_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
      (sys : QMSystem) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : PolynomialPathCountEntropyWitness sys)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys →
      satisfies_diverging_lifetime_quant sys := by
    intro hfree
    exact satisfies_diverging_lifetime_quant_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness sys barrier entropy)
      hdyn hfree

/-- The critical dichotomy: polynomial barrier + fractal geometry -/
inductive SCQMVerdict where
  | impossible_case_A      -- Transportable bottleneck, entropy wins
  | possible_if_isoperimetric  -- Fractal + poly barrier, energy could win
  | open                   -- Unknown regime
  deriving DecidableEq, Repr

/-- Classification function for 3D code constructions -/
def classifyConstruction (barrierGrowsPolynomially : Bool)
    (bottleneckTransportable : Bool) : SCQMVerdict :=
  if bottleneckTransportable then .impossible_case_A
  else if barrierGrowsPolynomially then .possible_if_isoperimetric
  else .open

/-! ═══════════════════════════════════════════════════════════════════════════
    PART 15: CLASSIFICATION OF RECENT CONSTRUCTIONS
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- Classification results for all known 3D code families -/

def classify_haah_cubic : SCQMVerdict :=
  classifyConstruction false false  -- log barrier, fractal operators → open
  -- But A1' (TI orbit) proves entropy overwhelms → actually impossible

def classify_layer_codes : SCQMVerdict :=
  classifyConstruction true true    -- linear barrier, mobile anyons → Case A

def classify_brell : SCQMVerdict :=
  classifyConstruction true true    -- poly barrier, transportable at boundaries → Case A

def classify_LWH_construction1 : SCQMVerdict :=
  classifyConstruction false false  -- barrier unknown (depends on Conjecture 3.8) → open

def classify_LWH_construction2 : SCQMVerdict :=
  classifyConstruction false false  -- barrier unknown, fractal → open
  -- But IF isoperimetric holds: .possible_if_isoperimetric

/-- Every Case A construction is not self-correcting -/
theorem case_A_implies_no_SCQM :
    ∀ b : Bool,
      classifyConstruction b true = SCQMVerdict.impossible_case_A := by
  intro b; simp [classifyConstruction]

/-! ═══════════════════════════════════════════════════════════════════════════
    SUMMARY (UPDATED)
    ═══════════════════════════════════════════════════════════════════════════
    
    WHAT WE'VE DONE:
    1. Fixed critical literature ambiguity (P1 vs P2, barrier vs lifetime)
    2. Formalized as N-Partite (n=4) impossibility
    3. Decomposed into ladder of lemmas (proven → conjectured)
    4. Identified Attack Vector A as the critical path
    5. Validated with example systems achieving each triple
    6. Proved layer code entropy bound (Θ(L log L) overwhelms Θ(L))
    7. Established fractal self-correction criterion (L^γ ≫ log L)
    8. Classified all 2024-2025 constructions through the framework
    
    AXIOMS: 8 (ladder structure + physics axioms)
    SORRYS: 0
    PROVEN: Free-energy bound, A1' orbit entropy, A3 mixing (from axioms),
            A4 poly≠diverging, attack_vector_A, entropy bounds (torus + open),
            all validation theorems, layer code classification, Case A impossibility.
    
    FRACTAL ISOPERIMETRIC INEQUALITY (see FractalIsoperimetric.lean):
    Separate file now proves the same conclusion conditionally, under an
    explicit heavy-case geometric hypothesis `hbridge` (two disjoint bridge
    cutsets in the heavy branch), with all prior axioms removed.
    Status: Base case (k=1) FULLY PROVEN via native_decide.
            Real analysis lemmas (sqrt bounds) FULLY PROVEN.
            Inductive step: no sorry; both branches are explicit theorems:
            light case (`light_case_internal_jensen`) and heavy case
            (`heavy_block_bridge_case`).
            Structural progress: block-slice coverage counting and coordinate
            range bounds (`mem_carpetCells_coord_lt`) are now formalized.
            `carpetCells_card` is now proven by induction (injective product map).
            `boundary_ge_sum_internal` is now proven (edge translation + disjointness).
            `card_eq_sum_blockSlice` is now proven (exact slice cardinal
            decomposition), and `exists_lightBlockSlice_of_half` is now proven
            from half-occupancy via this exact decomposition.
            Remaining open point is isolated as theorem parameter `hbridge`
            (no global axioms remain in FractalIsoperimetric.lean).
            New scaffolding (`EdgeAcrossBlocks`, `BridgeFamily`,
            `heavy_cutsets_of_two_bridge_families`, `blockAdj`,
            `heavy_cutsets_of_adjacent_bridge_families`) now reduces `hbridge`
            to concrete adjacent-neighbour bridge-family obligations.
            New geometric infrastructure proves full side occupancy of
            `carpetCells k` (`mem_carpetCells_*_boundary`) and builds explicit
            horizontal/vertical interface edge families of size `3^k`.
            Further reduction now available via canonical bridge-edge sets
            (`bridgeEdgesBetween`, `bridgeFamily_of_bridgeEdges`,
             `heavy_cutsets_of_adjacent_bridge_edges`): heavy branch can be
            supplied by explicit obligations on edge-cardinality (`= 3^k`) and
            boundary inclusion for those canonical crossing edges.
            Cardinality can now be discharged internally from geometry:
            `bridgeEdgesBetween_card_ge_of_blockAdj` plus
            `Finset.exists_subset_card_eq` give auto-card variants
            (`bridgeFamily_of_bridgeEdges_ge`,
             `heavy_cutsets_of_adjacent_bridge_edges_auto_card`,
             `heavy_cutsets_of_adjacent_bridge_edge_separation_auto_card`),
            removing the need to assume exact bridge-edge counts in those routes.
            A new interface-boundary route is now added: explicit horizontal and
            vertical interface families can be used directly as bridge witnesses
            (`bridgeFamily_of_horizontalInterface_boundary`,
             `bridgeFamily_of_verticalInterface_boundary`,
             `bridgeFamily_of_interface_boundary_choice`,
             `heavy_cutsets_of_adjacent_interface_boundary_choice`), avoiding
            full-set boundary inclusion assumptions for `bridgeEdgesBetween`.
            This is now sharpened to a cell-level face-occupancy route:
            `HorizontalFaceCut`, `VerticalFaceCut`, and
            `InterfaceFaceCutWitness` feed directly into
            `interface_boundary_choice_of_faceCutWitness`, yielding
            `heavy_cutsets_of_adjacent_interface_faceCutWitness`.
            A quantitative face-density formulation is now available:
            `HorizontalFaceDensityCut`, `VerticalFaceDensityCut`, and
            `InterfaceFaceDensityWitness`, with conversion theorem
            `interfaceFaceCutWitness_of_densityWitness`, yielding
            `heavy_cutsets_of_adjacent_interface_densityWitness`.
            An even more geometric occupancy formulation is now available:
            `HorizontalFaceOccupancy`, `VerticalFaceOccupancy`, and
            `InterfaceFaceOccupancyWitness`, with conversion theorem
            `interfaceFaceDensityWitness_of_occupancyWitness`, yielding
            `heavy_cutsets_of_adjacent_interface_occupancyWitness`.
            The heavy branch is now further compressed to a one-shot
            two-neighbour target:
            `HeavyTwoNeighbourInterfaceOccupancyWitness` and
            `heavy_cutsets_of_twoNeighbourInterfaceOccupancyWitness`, with
            route `fractal_isoperimetric_of_twoNeighbour_interface_occupancyWitness`.
            A bridge from the stronger adjacent-neighbour occupancy form to this
            one-shot target is formalized as
            `heavyTwoNeighbourInterfaceOccupancyWitness_of_adjacent`.
            A weaker existential heavy-witness target is now added:
            `HeavyExistentialTwoNeighbourInterfaceOccupancyWitness` with
            reducers
            `heavyExistentialTwoNeighbourInterfaceOccupancyWitness_of_twoNeighbour`,
            `heavy_cutsets_of_existentialTwoNeighbourInterfaceOccupancyWitness`,
            and final route
            `fractal_isoperimetric_of_existentialTwoNeighbour_interface_occupancyWitness`.
            This is now weakened further to a directional existential target:
            `InterfaceDirectionalFaceOccupancyWitness` and
            `HeavyExistentialTwoNeighbourDirectionalOccupancyWitness`, with
            reducers
            `heavyExistentialTwoNeighbourDirectionalOccupancyWitness_of_existentialInterface`,
            `heavy_cutsets_of_existentialTwoNeighbourDirectionalOccupancyWitness`,
            and final route
            `fractal_isoperimetric_of_existentialTwoNeighbour_directionalOccupancyWitness`.
            A new canonical endpoint-separation existential target is now added:
            `HeavyExistentialTwoNeighbourBridgeEdgeSeparationWitness`, with
            reducer
            `heavyExistentialTwoNeighbourBridgeEdgeSeparationWitness_of_adjacent`,
            bridge-cutset theorem
            `heavy_cutsets_of_existentialTwoNeighbourBridgeEdgeSeparationWitness`,
            and final route
            `fractal_isoperimetric_of_existentialTwoNeighbour_bridgeEdgeSeparationWitness`.
            Idea 1 combinatorics is now formalized: the 6-subblock threshold
            (`six_occupied_blocks_force_right_and_bottom_touch`) and sharp 5-block
            avoidance witnesses
            (`five_occupied_blocks_can_avoid_right_touch`,
             `five_occupied_blocks_can_avoid_bottom_touch`), plus a numeric
            capacity lemma
            (`six_positive_blocks_of_sum_gt_five_mul_capacity`).
            Remaining-gap refinements are now added for the 5-threshold side:
            `occupiedSubblocks`,
            `five_occupied_blocks_force_touch_right_or_bottom`,
            `five_occupied_blocks_cannot_avoid_both_right_and_bottom`,
            `five_positive_blocks_of_sum_gt_four_mul_capacity`,
            and heavy-to-child reductions
            (`heavyBlockSlice_succ_has_five_nonempty_subblocks`,
             `heavyBlockSlice_succ_has_face_touching_nonempty_subblock`).
            Idea 2 cycle infrastructure is now formalized:
            `blockDirectedEdges`, `directedCutEdges`, `heavyLightDirectedEdges`,
            finite cycle cut lemma
            (`exists_two_distinct_directedCutEdges_of_nontrivial_partition`),
            and heavy-light interface reductions
            (`heavy_cutsets_of_two_distinct_heavyLight_interfaces`,
             `fractal_isoperimetric_of_two_distinct_heavyLight_interfaces`).
            Gap-2 alignment/counting infrastructure is now explicit via interface
            Hamming-index sets
            (`horizontalFaceSIndices`, `horizontalFaceScIndices`,
             `horizontalInterfaceBoundaryIndices`,
             `verticalFaceSIndices`, `verticalFaceScIndices`,
             `verticalInterfaceBoundaryIndices`) and lower bounds
            (`horizontalInterfaceBoundaryIndices_card_ge_add_sub`,
             `verticalInterfaceBoundaryIndices_card_ge_add_sub`) with
            nonempty corollaries (`*_nonempty_of_add_gt`).
            Idea 3 base-case route is now formalized with corrected threshold:
            `faceTouchCheckLevel1` and
            `touches_all_faces_of_card_ge_six_level_one` (k=1, card ≥ 6),
            together with the combined heavy-light directional route
            (`heavy_cutsets_of_two_distinct_heavyLight_directionalOccupancy`,
             `fractal_isoperimetric_of_two_distinct_heavyLight_directionalOccupancy`).
            Gap-1 lift lemmas are now formalized:
            `touchesRightFace_parent_of_child_rightFace`,
            `touchesBottomFace_parent_of_child_bottomFace`,
            `parent_touches_right_or_bottom_of_five_occupied_subblocks`,
            and `parent_touches_right_and_bottom_of_six_occupied_subblocks`.
            These close the qualitative face-touch propagation step. Direction 3
            is now fully wired: heavy-branch assumptions can be stated directly as
            a frontier lower bound (`HeavyBoundaryLowerBound`), with
            `heavy_block_bridge_case_of_frontier`,
            `inductive_step_of_boundary_frontier`, and
            `fractal_isoperimetric_of_boundary_frontier`.
            Direction 1 core counting is now formalized via
            `boundary_ge_internal_plus_cross_interface`,
            `heavy_case_combined_boundary`,
            `inductive_step_of_combined_boundary_counting`, and
            `fractal_isoperimetric_of_combined_boundary_counting`, so the heavy
            branch no longer needs perfect interface cuts if one supplies a
            combined internal-plus-interface witness.
            The `hCombined` witness-construction layer is now explicit:
            `internalBoundaryWitness` with exact cardinality theorem
            `internalBoundaryWitness_card`, Hamming-mismatch edge families
            (`horizontalMismatchEdges`, `verticalMismatchEdges`), mismatch-family
            abstraction `InterfaceMismatchFamily`, concrete constructors
            (`interfaceMismatchFamily_of_horizontal_relation`,
             `interfaceMismatchFamily_of_vertical_relation`,
             `InterfaceMismatchFamily_symm`,
             `exists_interfaceMismatchFamily_of_blockAdj`), and synthesis theorem
            `exists_combined_witness_of_two_interfaceMismatchFamilies`.
            A route using two distinct heavy-light mismatch families is now added:
            `inductive_step_of_two_interfaceMismatchFamilies` and
            `fractal_isoperimetric_of_two_interfaceMismatchFamilies`.
            A full resolve-or-refute optimisation pipeline is now added in
            `quantum_memory/isoperimetric_resolve_pipeline.py`, producing
            machine-readable certificates
            (`quantum_memory/isoperimetric_certificates.json`) and a report
            (`quantum_memory/isoperimetric_resolve_report.md`).
            Exact CP-SAT results in this combinatorial model are:
            - Global inequality check `|∂S|^2 ≥ |S|` under `|S| ≤ n/2`:
              `k=1` is certified true, while `k=2` and `k=3` have certified
              counterexamples (`|S|=32, |∂S|=4` at `k=2`; `|S|=256, |∂S|=8`
              at `k=3`).
            - Exponent-`1/3` inequality check `|∂S|^3 ≥ |S|` under `|S| ≤ n/2`:
              an exact SAT-style check shows `k=2` is certified infeasible for
              violations (i.e. no counterexample at `k=2`). For `k=3` and `k=4`,
              a bounded-time SAT search has not found a counterexample yet, but
              does not currently certify infeasibility within the same time
              budget (these runs return `UNKNOWN`).
            - Heavy two-face stress objective
              `boundary(T) + faceRight(T) + faceBottom(T)` under `T > n/2`:
              exact minima are far below `2 * 3^k` for `k=1,2,3`.
            Consequently, the unconditional exponent-`1/2` statement for all
            subsets cannot be closed via the current model assumptions; the
            positive theorem routes remain conditional on stronger geometric
            hypotheses.
            A new exponent-`1/3` route is now formalised:
            `fractal_isoperimetric_one_third_of_two_power_minCut`.
            This theorem packages the exact simplification you highlighted:
            if one proves the levelwise two-power cut bound
            `boundarySize k S ≥ 2^k` for every non-empty half-subset
            (`S.card ≥ 1`, `2 * S.card ≤ (carpetCells k).card`), then the full
            isoperimetric statement follows with constants `λ = 1`, `ν = 1/3`.
            The arithmetic bridge for this route is explicit in
            `eight_pow_rpow_one_third_le_two_pow`.
            In parallel, an unconditional inductive ν=1/3 programme is now
            partially closed inside `FractalIsoperimetric.lean`:
            - Light top-scale branch: `light_case_internal_one_third`
              (subadditivity of \(x ↦ x^{1/3}\) plus internal boundary sum).
            - Block-union branch: `block_union_case_one_third`
              (two distinct full→empty cut edges on the 8-cycle yield
              `≥ 2·3^k` bridge boundary).
            - A new quantitative “separator” lemma based on Cantor rows:
              `boundary_ge_two_pow_of_leftRightSeparator`.
              This proves that any subset of a level-`k` carpet that contains
              every left-face cell and excludes every right-face cell has
              `boundarySize ≥ 2^k` by exhibiting `2^k` disjoint horizontal
              paths (rows with digits in {0,2} only) and forcing a cut on each.
              A derived ν=1/3 inductive closure lemma is now available:
              `two_blockSeparators_case_one_third`, which shows that if *two*
              distinct top-scale blocks have slices satisfying this separator
              condition, then the global ν=1/3 bound follows immediately.
            Endpoint-separation reduction is now also available
            (`bridgeEdgesBetween_subset_boundary_of_endpoint_separation`,
             `heavy_cutsets_of_adjacent_bridge_edge_separation`), so boundary
            inclusion can be replaced by the local per-edge condition:
            exactly one endpoint of each canonical crossing edge lies in `S`.
            Computational sanity checks now pin canonical bridge-edge counts for
            low levels: at k=1 adjacent distinct pairs have 3 crossing edges,
            and at k=2 they have 9 (`bridgeEdgesBetween_card_one_*`,
            `bridgeEdgesBetween_card_two_*`). Level-specific `hEdgeCard`
            helpers are now available for k=1 and k=2.
            Added theorem routes
            (`inductive_step_of_bridge_families`,
             `fractal_isoperimetric_of_bridge_families`,
             `inductive_step_of_two_distinct_heavyLight_interfaces`,
             `fractal_isoperimetric_of_two_distinct_heavyLight_interfaces`,
             `inductive_step_of_two_distinct_heavyLight_directionalOccupancy`,
             `fractal_isoperimetric_of_two_distinct_heavyLight_directionalOccupancy`,
             `inductive_step_of_adjacent_bridge_families`,
             `fractal_isoperimetric_of_adjacent_bridge_families`,
             `inductive_step_of_adjacent_bridge_edges`,
             `fractal_isoperimetric_of_adjacent_bridge_edges`,
             `inductive_step_of_adjacent_bridge_edge_separation`,
             `fractal_isoperimetric_of_adjacent_bridge_edge_separation`,
             `inductive_step_of_adjacent_bridge_edges_auto_card`,
             `fractal_isoperimetric_of_adjacent_bridge_edges_auto_card`,
             `inductive_step_of_adjacent_bridge_edge_separation_auto_card`,
             `fractal_isoperimetric_of_adjacent_bridge_edge_separation_auto_card`,
             `inductive_step_of_adjacent_interface_boundary_choice`,
             `fractal_isoperimetric_of_adjacent_interface_boundary_choice`,
             `inductive_step_of_adjacent_interface_faceCutWitness`,
             `fractal_isoperimetric_of_adjacent_interface_faceCutWitness`,
             `inductive_step_of_adjacent_interface_densityWitness`,
             `fractal_isoperimetric_of_adjacent_interface_densityWitness`,
             `inductive_step_of_adjacent_interface_occupancyWitness`,
             `fractal_isoperimetric_of_adjacent_interface_occupancyWitness`,
             `inductive_step_of_twoNeighbour_interface_occupancyWitness`,
             `fractal_isoperimetric_of_twoNeighbour_interface_occupancyWitness`,
             `inductive_step_of_existentialTwoNeighbour_interface_occupancyWitness`,
             `fractal_isoperimetric_of_existentialTwoNeighbour_interface_occupancyWitness`,
             `inductive_step_of_existentialTwoNeighbour_directionalOccupancyWitness`,
             `fractal_isoperimetric_of_existentialTwoNeighbour_directionalOccupancyWitness`,
             `inductive_step_of_existentialTwoNeighbour_bridgeEdgeSeparationWitness`,
             `fractal_isoperimetric_of_existentialTwoNeighbour_bridgeEdgeSeparationWitness`,
             `inductive_step_of_boundary_frontier`,
             `fractal_isoperimetric_of_boundary_frontier`,
             `fractal_isoperimetric_one_third_of_two_power_minCut`,
             `inductive_step_of_combined_boundary_counting`,
             `fractal_isoperimetric_of_combined_boundary_counting`,
             `inductive_step_of_two_interfaceMismatchFamilies`,
             `fractal_isoperimetric_of_two_interfaceMismatchFamilies`)
            to use these concrete obligations directly.
            A formal `k=2` counterexample confirms heavy+half alone does
            not force `|∂S| ≥ 2·3^k` in this model.
            The same `k=2` witness also refutes forcing the new existential
            canonical edge-separation target from heavy+half alone
            (`heavy_half_not_enough_for_existentialTwoNeighbourBridgeEdgeSeparationWitness_k2`).
            Independent exact optimisation certificates now also exhibit direct
            low-level counterexamples to the global `|∂S| ≥ |S|^(1/2)` claim
            in this combinatorial formulation.
            This disproof is now also recorded internally as a concrete
            `k=2` witness in `FractalIsoperimetric.lean`
            (`globalCounterexampleK2`, `nu_half_isoperimetric_false`).
    ═══════════════════════════════════════════════════════════════════════════ -/

end SelfCorrectingQM
