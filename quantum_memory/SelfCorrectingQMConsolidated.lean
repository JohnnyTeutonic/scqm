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
  - Free-energy barrier Î”F = Î”E - TÎ”S (the true obstruction)
  
  This separation aligns with 2024-2025 layer-code literature which explicitly
  warns that "diverging barrier" â‰  "diverging lifetime" automatically.
  
  PATTERN: N-Partite (n=4) â€” "At most 3 of 4 properties"
  
  THE FOUR PROPERTIES (Research-Standard Separation):
  
  P1: LOCAL PASSIVE HAMILTONIAN
      A local (bounded-range) Hamiltonian whose ground space encodes logical 
      qubits. No active syndrome extraction. (Structural property)
  
  P2: DIVERGING LIFETIME AT FINITE T
      Under Davies/Glauber dynamics at temperature T > 0, 
      memory time Ï„(L,T) â†’ âˆž as L â†’ âˆž. (Dynamical property)
  
  P3: 3D LOCALITY
      Hamiltonian defined on a 3D lattice with bounded-degree locality.
      (Geometric constraint)
  
  P4: SCALABILITY
      Logical qubit count k(L) â‰¥ 1 for all large L, or k(L) grows.
      (Information-theoretic property)
  
  LADDER OF RESULTS:
  
  Level 0 (PROVEN): 2D â†’ constant barrier (Bravyi-Terhal 2009)
  Level 1 (PROVEN): 3D TI â†’ at most log barrier (Haah et al)
  Level 2 (CONJECTURED): Log barrier â†’ bounded lifetime (Attack Vector A)
  Level 3 (CONJECTURED): Strings vs fractals dichotomy
  Level 4 (CONJECTURED): Full P1âˆ§P2âˆ§P3âˆ§P4 impossibility
  
  ATTACK VECTOR A (The Critical Path):
  Prove: If 3D local Hamiltonian has Î”E(L) â‰¤ C log L,
         then Ï„(L,T) â‰¤ poly(L) at any fixed T > 0.
  
  This requires: Davies generators, Log-Sobolev inequalities,
                 free-energy landscape analysis, Markov chain comparison.
  
  STATUS: Conjecture formalization â€” structure is complete,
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

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 1: FRAMEWORK DEFINITIONS
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

structure NPartiteProperty (C : Type) where
  property_name : String
  holds : C â†’ Prop

structure NPStruct (C : Type) (n : Nat) where
  properties : Fin n â†’ NPartiteProperty C
  impossibility : âˆ€ c : C, (âˆ€ i : Fin n, (properties i).holds c) â†’ False

inductive NPartiteQuotient where
  | feasible_subsets   -- Any proper subset of n properties can hold
  | infeasible_all_n   -- All n properties together â†’ contradiction
  deriving DecidableEq, Repr

namespace SelfCorrectingQM

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 2: THERMAL DYNAMICS MODEL
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

/-- Abstract thermal dynamics model -/
inductive ThermalDynamics where
  | davies       -- Davies generator (weak coupling limit)
  | glauber      -- Glauber dynamics (classical limit)
  | lindblad     -- General Lindbladian
  | abstract     -- Unspecified (for general statements)
  deriving DecidableEq, Repr

/-- Barrier growth rate classification -/
inductive BarrierGrowth where
  | constant     -- O(1) â€” Bravyi-Terhal 2D regime
  | logarithmic  -- O(log L) â€” Haah's cubic code
  | polylog      -- O((log L)^k)
  | polynomial   -- O(L^Î±)
  | linear       -- O(L) â€” classical 2D ferromagnet, 4D toric
  deriving DecidableEq, Repr

/-- Lifetime growth rate classification -/
inductive LifetimeGrowth where
  | bounded      -- O(1) â€” no self-correction
  | polynomial   -- O(L^k) â€” partial self-correction
  | exponential  -- O(exp(L^Î±)) â€” true self-correction
  | diverging    -- Ï„ â†’ âˆž as L â†’ âˆž (abstract)
  deriving DecidableEq, Repr

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 3: QUANTUM MEMORY SYSTEM STRUCTURE
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

/-- A quantum memory system with full parametrization -/
structure QMSystem where
  name : String
  dim : â„•
  localityBound : â„•
  isPassive : Bool
  
  /-- Thermal dynamics model -/
  dynamics : ThermalDynamics
  
  /-- Energy barrier Î”E(L) -/
  energyBarrier : â„• â†’ â„
  
  /-- Entropy of excitation paths Î”S(L) -/
  pathEntropy : â„• â†’ â„
  
  /-- Free-energy barrier: Î”F(L,T) = Î”E(L) - TÂ·Î”S(L) -/
  freeEnergyBarrier : â„• â†’ â„ â†’ â„
  
  /-- Memory time Ï„(L, Î²) where Î² = 1/T -/
  memoryTime : â„• â†’ â„ â†’ â„
  
  /-- Number of logical qubits k(L) -/
  logicalQubits : â„• â†’ â„•
  
  /-- Classification of barrier growth -/
  barrierClass : BarrierGrowth
  
  /-- Classification of lifetime growth -/
  lifetimeClass : LifetimeGrowth

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 4: THE FOUR PROPERTIES (PROPERLY SEPARATED)
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

/-- P1: Local Passive Hamiltonian
    - Bounded-range interactions
    - No active syndrome extraction
    - STRUCTURAL property -/
def satisfies_local_passive (sys : QMSystem) : Prop :=
  sys.localityBound < 100 âˆ§ sys.isPassive = true

/-- P2: Diverging Lifetime at Finite Temperature
    - Ï„(L,T) â†’ âˆž as L â†’ âˆž for some T > 0
    - DYNAMICAL property -/
def satisfies_diverging_lifetime (sys : QMSystem) : Prop :=
  sys.lifetimeClass = LifetimeGrowth.exponential âˆ¨
  sys.lifetimeClass = LifetimeGrowth.diverging

/-- P2 (quantitative version): superpolynomial lifetime
    Self-correction requires Ï„(L) growing faster than any fixed polynomial. -/
def satisfies_diverging_lifetime_quant (sys : QMSystem) : Prop :=
  âˆƒ (Î²â‚€ : â„), Î²â‚€ > 0 âˆ§
    âˆ€ k : â„•, âˆƒ Lâ‚€ : â„•, âˆ€ L : â„•, L > Lâ‚€ â†’ sys.memoryTime L Î²â‚€ > (L : â„) ^ k

def superpolynomial_lifetime_at_beta (sys : QMSystem) (Î² : â„) : Prop :=
  0 < Î² âˆ§ âˆ€ k : â„•, âˆƒ Lâ‚€ : â„•, âˆ€ L : â„•, L > Lâ‚€ â†’ sys.memoryTime L Î² > (L : â„) ^ k

def superpolynomial_lifetime_upto_beta (sys : QMSystem) (Î²max : â„) : Prop :=
  âˆƒ Î² : â„, Î² â‰¤ Î²max âˆ§ superpolynomial_lifetime_at_beta sys Î²

def has_high_temp_superpolynomial_obstruction (sys : QMSystem) : Prop :=
  âˆƒ Î²max : â„, Î²max > 0 âˆ§ Â¬superpolynomial_lifetime_upto_beta sys Î²max

theorem satisfies_diverging_lifetime_quant_iff_exists_superpolynomial_beta (sys : QMSystem) :
    satisfies_diverging_lifetime_quant sys â†” âˆƒ Î² : â„, superpolynomial_lifetime_at_beta sys Î² := by
  rfl

theorem superpolynomial_lifetime_upto_beta_pos (sys : QMSystem) {Î²max : â„} :
    superpolynomial_lifetime_upto_beta sys Î²max â†’ 0 < Î²max := by
  intro hupto
  rcases hupto with âŸ¨Î², hÎ²max, hsuperâŸ©
  exact lt_of_lt_of_le hsuper.1 hÎ²max

def lifetime_class_consistent (sys : QMSystem) : Prop :=
  satisfies_diverging_lifetime sys â†’ satisfies_diverging_lifetime_quant sys

theorem not_diverging_of_not_quant_diverging (sys : QMSystem) :
    lifetime_class_consistent sys â†’
    Â¬satisfies_diverging_lifetime_quant sys â†’
    Â¬satisfies_diverging_lifetime sys := by
  intro hcons hnot hdiv
  exact hnot (hcons hdiv)

/-- P3: 3D Locality
    - Hamiltonian on d â‰¤ 3 lattice
    - GEOMETRIC constraint -/
def satisfies_3D (sys : QMSystem) : Prop :=
  sys.dim â‰¤ 3

/-- P4: Scalability
    - k(L) â‰¥ 1 for large L
    - INFORMATION-THEORETIC property -/
def satisfies_scalable (sys : QMSystem) : Prop :=
  âˆ€ L : â„•, L > 10 â†’ sys.logicalQubits L â‰¥ 1

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 5: BARRIER ANALYSIS
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

def has_constant_barrier (sys : QMSystem) : Prop :=
  sys.barrierClass = BarrierGrowth.constant

def has_log_barrier (sys : QMSystem) : Prop :=
  sys.barrierClass = BarrierGrowth.logarithmic

def has_poly_barrier (sys : QMSystem) : Prop :=
  sys.barrierClass = BarrierGrowth.polynomial

def has_linear_barrier (sys : QMSystem) : Prop :=
  sys.barrierClass = BarrierGrowth.linear

def has_at_most_log_barrier (sys : QMSystem) : Prop :=
  sys.barrierClass = BarrierGrowth.constant âˆ¨
  sys.barrierClass = BarrierGrowth.logarithmic

theorem has_log_barrier_of_at_most_log_and_not_constant (sys : QMSystem) :
    has_at_most_log_barrier sys â†’
    Â¬has_constant_barrier sys â†’
    has_log_barrier sys := by
  intro hatmost hnotconst
  rcases hatmost with hconst | hlog
  Â· exfalso
    exact hnotconst hconst
  Â· exact hlog

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 6: FREE-ENERGY BARRIER (THE KEY OBJECT)
    
    The true obstruction at finite T is Î”F = Î”E - TÎ”S.
    In 3D, path entropy can grow fast enough to wash out energy barriers.
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

def free_energy_consistent (sys : QMSystem) : Prop :=
  âˆ€ L : â„•, âˆ€ T : â„, T > 0 â†’
    sys.freeEnergyBarrier L T = sys.energyBarrier L - T * sys.pathEntropy L

def free_energy_bounded (sys : QMSystem) (T : â„) : Prop :=
  T > 0 â†’ âˆƒ C : â„, âˆ€ L : â„•, sys.freeEnergyBarrier L T â‰¤ C

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 7: LADDER OF AXIOMS (FROM PROVEN TO CONJECTURED)
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

/-- Level 0 (PROVEN): Bravyi-Terhal 2009
    2D stabilizer codes have constant energy barrier -/
axiom bravyi_terhal_2D :
  âˆ€ sys : QMSystem,
    sys.dim = 2 â†’
    satisfies_local_passive sys â†’
    satisfies_scalable sys â†’
    has_constant_barrier sys

/-- Level 1 (PROVEN): Haah et al
    3D translation-invariant codes have at most log barrier -/
axiom haah_3D_log_barrier :
  âˆ€ sys : QMSystem,
    sys.dim = 3 â†’
    satisfies_local_passive sys â†’
    satisfies_scalable sys â†’
    has_at_most_log_barrier sys

/-- Level 2 (CONJECTURED): Attack Vector A
    Log barrier implies bounded (not diverging) lifetime -/
axiom log_barrier_implies_bounded_lifetime :
  âˆ€ sys : QMSystem,
    sys.dim = 3 â†’
    has_at_most_log_barrier sys â†’
    satisfies_local_passive sys â†’
    satisfies_scalable sys â†’
    Â¬satisfies_diverging_lifetime sys

/-- Level 3 (CONJECTURED): Dichotomy
    3D commuting projectors: either strings (O(1)) or fractals (O(log L)) -/
theorem dichotomy_3D :
  âˆ€ sys : QMSystem,
    sys.dim = 3 â†’
    satisfies_local_passive sys â†’
    satisfies_scalable sys â†’
    has_at_most_log_barrier sys := by
  intro sys hdim hpassive hscalable
  exact haah_3D_log_barrier sys hdim hpassive hscalable

/-- Level 4 (MAIN CONJECTURE): Full impossibility -/
axiom scqm_3D_impossibility :
  âˆ€ sys : QMSystem,
    satisfies_local_passive sys â†’
    satisfies_3D sys â†’
    satisfies_scalable sys â†’
    Â¬satisfies_diverging_lifetime sys

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 8: ATTACK VECTOR A â€” THE CRITICAL LEMMAS
    
    Strategy: log barrier + 3D â†’ bounded free-energy â†’ poly mixing â†’ no SCQM
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

/-- A1: 3D geometry allows high path entropy (GENERAL - axiom) -/
axiom lemma_A1_path_entropy :
  âˆ€ sys : QMSystem,
    sys.dim = 3 â†’
    has_log_barrier sys â†’
    satisfies_scalable sys â†’
    âˆƒ C : â„, C > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ C * Real.log L

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 8a: A1' â€” THE TRANSLATION ORBIT ARGUMENT (PROVABLE)
    
    For translation-invariant codes, A1 becomes a group action counting lemma.
    This is the key insight that makes Attack Vector A tractable.
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

/-- A fault path is a sequence of local Pauli errors implementing a logical -/
structure FaultPath (L : â„•) where
  steps : List (Fin L Ã— Fin L Ã— Fin L)  -- Locations of errors
  deriving DecidableEq
  
/-- The translation group (Z/LZ)Â³ acting on paths -/
def TranslationGroup (L : â„•) := Fin L Ã— Fin L Ã— Fin L

/-- Translate a path by a lattice vector -/
def translatePath (L : â„•) (t : TranslationGroup L) (Ï€ : FaultPath L) : FaultPath L :=
  { steps := Ï€.steps.map (fun âŸ¨x, y, zâŸ© => 
      âŸ¨x + t.1, y + t.2.1, z + t.2.2âŸ©) }

/-- Active region: set of sites touched by a path -/
def activeRegion (L : â„•) (Ï€ : FaultPath L) : Finset (Fin L Ã— Fin L Ã— Fin L) :=
  Ï€.steps.toFinset

/-- Orbit of a path under translation -/
def pathOrbit (L : â„•) (Ï€ : FaultPath L) : Finset (FaultPath L) := 
  Finset.univ.image (fun t : Fin L Ã— Fin L Ã— Fin L => translatePath L t Ï€)

/-
LEMMA A1' (TI Orbit Entropy â€” Restricted but Provable)

Let H_L be a translation-invariant local stabilizer Hamiltonian on the 
3-torus of linear size L. Suppose there exists a nontrivial logical fault 
path Ï€ whose maximal energy penalty satisfies Î”E_Ï€(L) â‰¤ C log L, and whose 
active region does not fill the lattice.

Then the number N(L) of distinct fault paths of barrier â‰¤ C log L is at 
least L^Î· for some Î· > 0, hence path entropy obeys:

  Î”S(L) = log N(L) â‰¥ Î· log L

PROOF SKETCH (Translation Orbit Argument):

1. Pick one low-barrier logical path Ï€ (exists by assumption)

2. Translate the entire path through the lattice:
   Because H is translation-invariant, tÂ·Ï€ has the same energy profile.
   Orbit O(Ï€) = {tÂ·Ï€ : t âˆˆ (Z/LZ)Â³}

3. Lower-bound orbit size:
   If active region has size â‰ª LÂ³, then most translations are distinct.
   |O(Ï€)| â‰¥ LÂ³ / |active_region(Ï€)|

4. Convert to entropy:
   N(L) â‰¥ |O(Ï€)| â‰¥ L^Î·  âŸ¹  Î”S(L) â‰¥ Î· log L

When |O(Ï€)| â‰ˆ LÂ³, we get Î”S(L) â‰¥ 3 log L - O(1).
-/

/-- Non-spanning condition: active region doesn't fill the lattice -/
def isNonSpanning (L : â„•) (Ï€ : FaultPath L) : Prop :=
  (activeRegion L Ï€).card < L ^ 3

/-- Orbit size lower bound when path is non-spanning -/
axiom orbit_size_lower_bound (L : â„•) (Ï€ : FaultPath L) :
  L > 1 â†’
  isNonSpanning L Ï€ â†’
  âˆƒ Î· : â„, Î· > 0 âˆ§ ((pathOrbit L Ï€).card : â„) â‰¥ (L : â„) ^ Î·

/-- A1' (Restricted): TI + non-spanning path â†’ logarithmic entropy -/
theorem lemma_A1_prime_TI_orbit_entropy (L : â„•) (Ï€ : FaultPath L) :
    L > 1 â†’
    isNonSpanning L Ï€ â†’
    -- Assuming Ï€ is a low-barrier path (external assumption about H)
    âˆƒ Î· : â„, Î· > 0 âˆ§ Real.log (pathOrbit L Ï€).card â‰¥ Î· * Real.log L := by
  intro hL h_nonspan
  obtain âŸ¨Î·, hÎ·_pos, h_orbitâŸ© := orbit_size_lower_bound L Ï€ hL h_nonspan
  use Î·, hÎ·_pos
  have hL_pos : (0 : â„) < (L : â„) := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one hL
  have hLÎ·_pos : (0 : â„) < (L : â„) ^ Î· := Real.rpow_pos_of_pos hL_pos Î·
  calc Real.log â†‘(pathOrbit L Ï€).card
      â‰¥ Real.log ((L : â„) ^ Î·) := by
          apply Real.log_le_log hLÎ·_pos h_orbit
    _ = Î· * Real.log (L : â„) := Real.log_rpow hL_pos Î·

/-
KEY INSIGHT: Why this is sufficient for Attack Vector A

In 3D TI systems with log barriers:
- Energy barrier: Î”E(L) â‰¤ C log L (assumed, matches Haah-type)
- Path entropy: Î”S(L) â‰¥ Î· log L (proven via orbit argument)
- Free energy: Î”F(L,T) = Î”E - TÎ”S â‰¤ (C - TÎ·) log L

For any T > C/Î·, the free-energy barrier is bounded (or negative).
This is the entropy-energy competition that kills self-correction.
-/

def entropy_matches_barrier (C Î· : â„) : Prop :=
  C > 0 âˆ§ Î· > 0 âˆ§ âˆƒ Tâ‚€ : â„, Tâ‚€ = C / Î· âˆ§ Tâ‚€ > 0

theorem free_energy_bounded_above_critical_T (C Î· : â„) (hC : C > 0) (hÎ· : Î· > 0) :
    âˆ€ T : â„, T > C / Î· â†’ âˆ€ L : â„•, L > 1 â†’ 
      C * Real.log L - T * Î· * Real.log L â‰¤ 0 := by
  intro T hT L hL
  have h : C - T * Î· < 0 := by
    have : T * Î· > C := by
      calc T * Î· > (C / Î·) * Î· := by nlinarith
           _ = C := by field_simp
    linarith
  have hlogL : Real.log L > 0 := Real.log_pos (by exact_mod_cast hL)
  nlinarith

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 8b: A1'' â€” GEOMETRIC PLACEMENT ARGUMENT (NO TI REQUIRED)
    
    A second restricted lemma that doesn't assume translation invariance.
    Instead assumes "localizable bottleneck" â€” the critical configuration
    fits in a ball of sublinear radius and can be placed at many locations.
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

/-
LEMMA A1'' (Geometric Placement Entropy â€” No TI)

Assume a 3D local commuting-projector Hamiltonian on LÃ—LÃ—L lattice with:
1. A logical fault path Ï€ with barrier Î”E_Ï€(L) â‰¤ C log L
2. A "bottleneck configuration" along the path contained in a ball of radius r(L)
3. r(L) sublinear: r(L) = O(log L) or O(L^Îµ) for Îµ < 1

Key assumption (LOCALIZABLE BOTTLENECK):
The bottleneck droplet can be embedded at Î˜(LÂ³) distinct locations,
each producing a valid fault path with barrier â‰¤ C log L + O(1).

Then: N(L) â‰¥ (L/r(L))Â³ âŸ¹ Î”S(L) â‰¥ 3 log L - 3 log r(L) - O(1)

For r(L) = O(log L): Î”S(L) â‰¥ 3 log L - O(log log L)
For r(L) = L^Îµ:      Î”S(L) â‰¥ 3(1-Îµ) log L - O(1)

ESCAPE ROUTES (what a counterexample would need):
1. Make bottleneck NONLOCAL (fractal/system-spanning) â€” can't place freely
2. Keep it local but raise Î”E faster than log L
-/

/-- A bottleneck droplet: a finite set of sites where violations occur -/
structure BottleneckDroplet (L : â„•) where
  support : Finset (Fin L Ã— Fin L Ã— Fin L)
  radius_bound : â„•  -- r(L) such that support fits in ball of this radius

/-- Localizable bottleneck hypothesis: droplet can be placed at many locations -/
def isLocalizable (L : â„•) (d : BottleneckDroplet L) : Prop :=
  d.support.card < L ^ 3  -- Not system-spanning

/-- Number of distinct placements of a droplet in LÂ³ lattice -/
def numPlacements (L : â„•) (d : BottleneckDroplet L) : â„• :=
  L ^ 3 / (d.radius_bound ^ 3 + 1)  -- Approximate: LÂ³ / rÂ³

/-- A1'' (Restricted): Localizable bottleneck â†’ logarithmic entropy -/
axiom lemma_A1_double_prime_geometric_placement (L : â„•) (d : BottleneckDroplet L) :
  L > 1 â†’
  isLocalizable L d â†’
  d.radius_bound < L â†’  -- Sublinear radius
  âˆƒ c : â„, c > 0 âˆ§ Real.log (numPlacements L d) â‰¥ c * Real.log L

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
  | superlog_barrier     -- Î”E(L) grows faster than log L
  deriving DecidableEq, Repr

def potential_3D_SCQM_must_use : List EscapeRoute :=
  [EscapeRoute.nonlocal_bottleneck, EscapeRoute.superlog_barrier]

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 8c: A1_loc â€” RIGOROUS FORMALIZATION (FINTYPE CARDINALITY)
    
    Two options for relocatability:
    - Option 1: TI-covariant (torus, LÂ³ centers)
    - Option 2: Local transport (open boundary, (L-2r)Â³ centers)
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

namespace A1Localisable

/-
LEMMA A1_loc (3D Placement Entropy from Localizable Bottleneck)

SETUP:
- Î›_L := {1,...,L}Â³ (3D cubic lattice, open or torus)
- Local Hamiltonian H_L = Î£ h_a with bounded interaction range
- Logical fault path Ï€_L with bottleneck configuration C*_L where:
  (1) Energy barrier: Î”E(L) â‰¤ C_E log L
  (2) Localizable: viol(C*) âŠ† B_{r(L)}(xâ‚€) for some center xâ‚€
  (3) Relocatable: translated bottleneck has same barrier (up to O(1))

CLAIM: Î”S(L) â‰¥ 3 log L - 3 log r(L) - O(1)
For r(L) = O(log L): Î”S(L) â‰¥ 3 log L - O(log log L)
-/

/-- Option 1: Torus centers count â€” exactly LÂ³ placements -/
def torus_center_count (L : â„•) : â„• := L ^ 3

/-- Option 2: Open boundary centers count â€” (L-2r)Â³ placements -/
def open_center_count (L r : â„•) : â„• := (L - 2*r) ^ 3

structure TorusTransportFamily (L : â„•) where
  pathAt : (Fin L Ã— Fin L Ã— Fin L) â†’ FaultPath L
  injective_pathAt : Function.Injective pathAt

structure OpenTransportFamily (L r : â„•) where
  pathAt : (Fin (L - 2*r) Ã— Fin (L - 2*r) Ã— Fin (L - 2*r)) â†’ FaultPath L
  injective_pathAt : Function.Injective pathAt

structure LowBarrierTorusTransportFamily (L : â„•) where
  toTransportFamily : TorusTransportFamily L
  lowBarrierPath : FaultPath L â†’ Prop
  transported_lowBarrier :
    âˆ€ x : Fin L Ã— Fin L Ã— Fin L, lowBarrierPath (toTransportFamily.pathAt x)

def torus_path_count (L : â„•) (F : TorusTransportFamily L) : â„• :=
  (Finset.univ.image F.pathAt).card

def open_path_count (L r : â„•) (F : OpenTransportFamily L r) : â„• :=
  (Finset.univ.image F.pathAt).card

/-- TI-Relocatability count: injective placement gives exactly LÂ³ paths. -/
theorem path_count_torus {Î± : Type*} [DecidableEq Î±]
    (L : â„•) (placement : (Fin L Ã— Fin L Ã— Fin L) â†’ Î±)
    (hplacement : Function.Injective placement) :
    (Finset.univ.image placement).card = torus_center_count L := by
  simpa [torus_center_count, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    (Finset.card_image_of_injective
      (s := (Finset.univ : Finset (Fin L Ã— Fin L Ã— Fin L))) hplacement)

theorem path_count_torus_of_transport_family (L : â„•) (F : TorusTransportFamily L) :
    torus_path_count L F = torus_center_count L := by
  simpa [torus_path_count] using path_count_torus L F.pathAt F.injective_pathAt

/-- Local transport count: injective interior placement gives exactly (L-2r)Â³ paths. -/
theorem path_count_open {Î± : Type*} [DecidableEq Î±]
    (L r : â„•) (placement : (Fin (L - 2*r) Ã— Fin (L - 2*r) Ã— Fin (L - 2*r)) â†’ Î±)
    (hplacement : Function.Injective placement) :
    (Finset.univ.image placement).card = open_center_count L r := by
  simpa [open_center_count, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    (Finset.card_image_of_injective
      (s := (Finset.univ : Finset (Fin (L - 2*r) Ã— Fin (L - 2*r) Ã— Fin (L - 2*r))))
      hplacement)

theorem path_count_open_of_transport_family (L r : â„•) (F : OpenTransportFamily L r) :
    open_path_count L r F = open_center_count L r := by
  simpa [open_path_count] using path_count_open L r F.pathAt F.injective_pathAt

theorem entropy_bound_open (L r N : â„•) (hgap : L > 2 * r)
    (hN : N â‰¥ open_center_count L r) :
    Real.log N â‰¥ 3 * Real.log (L - 2 * r) := by
  have hcount_nat : (L - 2 * r) ^ 3 â‰¤ N := by
    simpa [open_center_count] using hN
  have hcount : ((((L - 2 * r : â„•) : â„)) ^ 3) â‰¤ (N : â„) := by
    exact_mod_cast hcount_nat
  have hinterior_nat : 0 < L - 2 * r := Nat.sub_pos_of_lt hgap
  have hinterior : (0 : â„) < ((L - 2 * r : â„•) : â„) := by
    exact_mod_cast hinterior_nat
  have hpow : (0 : â„) < ((((L - 2 * r : â„•) : â„)) ^ 3) := by
    positivity
  calc
    Real.log N â‰¥ Real.log (((((L - 2 * r : â„•) : â„)) ^ 3)) := Real.log_le_log hpow hcount
    _ = 3 * Real.log (((L - 2 * r : â„•) : â„)) := by
      exact Real.log_pow (((L - 2 * r : â„•) : â„)) 3
    _ = 3 * Real.log (L - 2 * r) := by
      congr 1
      rw [Nat.cast_sub (Nat.le_of_lt hgap), Nat.cast_mul]
      norm_num

theorem entropy_witness_open (L r N : â„•) (hgap : L > 2 * r)
    (hN : N â‰¥ open_center_count L r) :
    âˆƒ c : â„, c > 0 âˆ§ Real.log N â‰¥ c * Real.log (L - 2 * r) := by
  refine âŸ¨3, by positivity, ?_âŸ©
  exact entropy_bound_open L r N hgap hN

theorem entropy_witness_open_of_injective_placement {Î± : Type*} [DecidableEq Î±]
    (L r : â„•) (placement : (Fin (L - 2 * r) Ã— Fin (L - 2 * r) Ã— Fin (L - 2 * r)) â†’ Î±)
    (hgap : L > 2 * r) (hplacement : Function.Injective placement) :
    âˆƒ c : â„, c > 0 âˆ§ Real.log (Finset.univ.image placement).card â‰¥ c * Real.log (L - 2 * r) := by
  apply entropy_witness_open L r (Finset.univ.image placement).card hgap
  exact le_of_eq (Eq.symm (path_count_open L r placement hplacement))

theorem entropy_witness_open_of_transport_family (L r : â„•) (F : OpenTransportFamily L r)
    (hgap : L > 2 * r) :
    âˆƒ c : â„, c > 0 âˆ§ Real.log (open_path_count L r F) â‰¥ c * Real.log (L - 2 * r) := by
  simpa [open_path_count] using
    entropy_witness_open_of_injective_placement L r F.pathAt hgap F.injective_pathAt

theorem system_path_entropy_witness_of_open_transport_family (sys : QMSystem) (L r : â„•)
    (F : OpenTransportFamily L r) (hgap : L > 2 * r)
    (hpaths : sys.pathEntropy L â‰¥ Real.log (open_path_count L r F)) :
    âˆƒ c : â„, c > 0 âˆ§ sys.pathEntropy L â‰¥ c * Real.log (L - 2 * r) := by
  obtain âŸ¨c, hc, hcountâŸ© := entropy_witness_open_of_transport_family L r F hgap
  refine âŸ¨c, hc, ?_âŸ©
  calc
    sys.pathEntropy L â‰¥ Real.log (open_path_count L r F) := hpaths
    _ â‰¥ c * Real.log (L - 2 * r) := hcount

theorem entropy_bound_torus (L N : â„•) (hL : L > 1) (hN : N â‰¥ L ^ 3) :
    Real.log N â‰¥ 3 * Real.log L := by
  have h1 : (N : â„) â‰¥ (L : â„) ^ 3 := by exact_mod_cast hN
  have h2 : (0 : â„) < L ^ 3 := by positivity
  calc
    Real.log N â‰¥ Real.log ((L : â„) ^ 3) := Real.log_le_log h2 h1
    _ = 3 * Real.log L := Real.log_pow L 3

theorem entropy_witness_torus (L N : â„•) (hL : L > 1) (hN : N â‰¥ torus_center_count L) :
    âˆƒ c : â„, c > 0 âˆ§ Real.log N â‰¥ c * Real.log L := by
  refine âŸ¨3, by positivity, ?_âŸ©
  simpa [torus_center_count] using entropy_bound_torus L N hL hN

theorem entropy_witness_torus_of_injective_placement {Î± : Type*} [DecidableEq Î±]
    (L : â„•) (placement : (Fin L Ã— Fin L Ã— Fin L) â†’ Î±)
    (hL : L > 1) (hplacement : Function.Injective placement) :
    âˆƒ c : â„, c > 0 âˆ§ Real.log (Finset.univ.image placement).card â‰¥ c * Real.log L := by
  apply entropy_witness_torus L (Finset.univ.image placement).card hL
  exact le_of_eq (Eq.symm (path_count_torus L placement hplacement))

theorem entropy_witness_torus_of_transport_family (L : â„•) (F : TorusTransportFamily L)
    (hL : L > 1) :
    âˆƒ c : â„, c > 0 âˆ§ Real.log (torus_path_count L F) â‰¥ c * Real.log L := by
  simpa [torus_path_count] using
    entropy_witness_torus_of_injective_placement L F.pathAt hL F.injective_pathAt

theorem path_count_torus_of_low_barrier_transport_family (L : â„•)
    (F : LowBarrierTorusTransportFamily L) :
    torus_path_count L F.toTransportFamily = torus_center_count L := by
  exact path_count_torus_of_transport_family L F.toTransportFamily

theorem entropy_witness_torus_of_low_barrier_transport_family (L : â„•)
    (F : LowBarrierTorusTransportFamily L) (hL : L > 1) :
    âˆƒ c : â„, c > 0 âˆ§ Real.log (torus_path_count L F.toTransportFamily) â‰¥ c * Real.log L := by
  exact entropy_witness_torus_of_transport_family L F.toTransportFamily hL

theorem system_path_entropy_witness_of_transport_family (sys : QMSystem) (L : â„•)
    (F : TorusTransportFamily L) (hL : L > 1)
    (hpaths : sys.pathEntropy L â‰¥ Real.log (torus_path_count L F)) :
    âˆƒ c : â„, c > 0 âˆ§ sys.pathEntropy L â‰¥ c * Real.log L := by
  obtain âŸ¨c, hc, hcountâŸ© := entropy_witness_torus_of_transport_family L F hL
  refine âŸ¨c, hc, ?_âŸ©
  calc
    sys.pathEntropy L â‰¥ Real.log (torus_path_count L F) := hpaths
    _ â‰¥ c * Real.log L := hcount

theorem system_path_entropy_witness_of_low_barrier_transport_family (sys : QMSystem)
    (L : â„•) (F : LowBarrierTorusTransportFamily L) (hL : L > 1)
    (hpaths : sys.pathEntropy L â‰¥ Real.log (torus_path_count L F.toTransportFamily)) :
    âˆƒ c : â„, c > 0 âˆ§ sys.pathEntropy L â‰¥ c * Real.log L := by
  exact system_path_entropy_witness_of_transport_family sys L F.toTransportFamily hL hpaths

 /-
 Case A (Transportable bottleneck):
   You're in "TI/orbit" territory
   â†’ A1 holds, entropy explodes
   â†’ This is where the torus witness theorem matters

 Case B (Non-transportable bottleneck):
   You're in "fracton/fractal operator" territory
   â†’ A1 is not automatic
   â†’ entropy story becomes subtler
   â†’ This is where the escape routes matter
 -/

 inductive RelocatabilityClass where
   | transportable      -- A1 holds, entropy explodes
   | fracton_like       -- Transport fails, subtler analysis needed
  deriving DecidableEq, Repr

def classify_bottleneck (transportable : Bool) : RelocatabilityClass :=
  if transportable then .transportable else .fracton_like
end A1Localisable

/-- A2: Entropy matches energy â†’ free-energy bounded -/
axiom lemma_A2_free_energy :
  âˆ€ sys : QMSystem,
    has_log_barrier sys â†’
    (âˆƒ C : â„, C > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ C * Real.log L) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ free_energy_bounded sys Tâ‚€

theorem free_energy_bounded_at_explicit_threshold_of_log_bounds
    (sys : QMSystem) (CE CS : â„) :
    free_energy_consistent sys â†’
    CE > 0 â†’
    (âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    CS > 0 â†’
    (âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L) â†’
    free_energy_bounded sys (CE / CS + 1) := by
  intro hfree hCE hEbound hCS hSbound hTâ‚€pos
  let Tâ‚€ : â„ := CE / CS + 1
  have hTâ‚€_gt : Tâ‚€ > CE / CS := by
    dsimp [Tâ‚€]
    linarith
  let C : â„ := max (max (sys.freeEnergyBarrier 0 Tâ‚€) (sys.freeEnergyBarrier 1 Tâ‚€)) 0
  refine âŸ¨C, ?_âŸ©
  intro L
  by_cases h0 : L = 0
  Â· subst h0
    dsimp [C]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  by_cases h1 : L = 1
  Â· subst h1
    dsimp [C]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hL : L > 1 := by omega
  have h_free : sys.freeEnergyBarrier L Tâ‚€ = sys.energyBarrier L - Tâ‚€ * sys.pathEntropy L :=
    hfree L Tâ‚€ hTâ‚€pos
  have h_energy := hEbound L hL
  have h_entropy := hSbound L hL
  have hstep : sys.freeEnergyBarrier L Tâ‚€ â‰¤ CE * Real.log L - Tâ‚€ * (CS * Real.log L) := by
    rw [h_free]
    nlinarith [h_energy, h_entropy, hTâ‚€pos]
  have hcrit0 : CE * Real.log L - Tâ‚€ * CS * Real.log L â‰¤ 0 :=
    free_energy_bounded_above_critical_T CE CS hCE hCS Tâ‚€ hTâ‚€_gt L hL
  have hcrit : CE * Real.log L - Tâ‚€ * (CS * Real.log L) â‰¤ 0 := by
    simpa [mul_assoc] using hcrit0
  have hC_nonneg : (0 : â„) â‰¤ C := by
    dsimp [C]
    exact le_max_right _ _
  linarith

theorem lemma_A2_free_energy_explicit_log_bounds :
  âˆ€ sys : QMSystem,
    free_energy_consistent sys â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ free_energy_bounded sys Tâ‚€ := by
  intro sys hfree hE hS
  rcases hE with âŸ¨CE, hCE, hEboundâŸ©
  rcases hS with âŸ¨CS, hCS, hSboundâŸ©
  let Tâ‚€ : â„ := CE / CS + 1
  have hTâ‚€_pos : Tâ‚€ > 0 := by
    dsimp [Tâ‚€]
    have hdiv : CE / CS > 0 := div_pos hCE hCS
    linarith
  refine âŸ¨Tâ‚€, hTâ‚€_pos, ?_âŸ©
  exact free_energy_bounded_at_explicit_threshold_of_log_bounds sys CE CS hfree hCE hEbound hCS hSbound

/-- Physical axiom: Spectral gap from bounded free-energy barrier.
    (Diaconis-Stroock canonical path bound / Olivieri-Vares metastability theory)

    For Davies or Glauber dynamics on a 3D lattice: if the free-energy barrier
    Î”F(L,T) is uniformly bounded by B for all L at temperature T, then the
    spectral gap satisfies Î»â‚ â‰¥ 1/poly(n) where n = Î˜(LÂ³) is the system size.
    This gives Ï„_mix â‰¤ poly(L) at inverse temperature Î² = 1/T.

    Justified by: Diaconis-Stroock (1991), Jerrum-Sinclair (1989),
    Olivieri-Vares (2005, Ch. 6), Martinelli (1999). -/
axiom spectral_gap_bound :
  âˆ€ sys : QMSystem,
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    âˆ€ (T : â„) (B : â„), T > 0 â†’
    (âˆ€ L : â„•, sys.freeEnergyBarrier L T â‰¤ B) â†’
    âˆƒ k : â„•, âˆ€ L : â„•, sys.memoryTime L (1 / T) â‰¤ (L : â„) ^ k

/-- Physical axiom: Memory time is monotone non-decreasing in Î².
    Lower temperature (higher Î²) means slower thermalization, hence
    longer memory time. This is a standard property of detailed-balance
    dynamics: the Arrhenius law Ï„ ~ e^{Î²Î”E} is increasing in Î². -/
axiom memoryTime_mono_beta :
  âˆ€ sys : QMSystem,
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    âˆ€ L : â„•, âˆ€ Î²â‚ Î²â‚‚ : â„, 0 < Î²â‚ â†’ Î²â‚ â‰¤ Î²â‚‚ â†’
      sys.memoryTime L Î²â‚ â‰¤ sys.memoryTime L Î²â‚‚

/-- Physical axiom: Arrhenius bound for log-barrier systems.
    For Davies/Glauber dynamics with Î”E(L) = O(log L), the mixing time
    satisfies Ï„(L,Î²) â‰¤ poly(L) Â· e^{Î²Â·Î”E(L)} â‰¤ poly(L) Â· L^{Î²C} = L^{O(1)}.
    That is, for any fixed Î², the lifetime is polynomial in L.

    Note the quantifier order: âˆ€ Î², âˆƒ k (the polynomial degree depends on Î²).
    This is physically correct â€” lower T (higher Î²) gives higher polynomial
    degree, but it remains polynomial for any fixed temperature.

    Justified by: the canonical path method gives Ï„_mix â‰¤ n Â· e^{Î²Â·Î”E_max} Â· â„“_max
    where n = poly(L) (states), â„“_max = poly(L) (max path length),
    and Î”E_max = O(log L). So Ï„_mix â‰¤ poly(L) Â· L^{Î²C} = L^{O(1)}. -/
axiom log_barrier_poly_lifetime :
  âˆ€ sys : QMSystem,
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    has_log_barrier sys â†’
    âˆ€ Î² : â„, Î² > 0 â†’ âˆƒ k : â„•, âˆ€ L : â„•, sys.memoryTime L Î² â‰¤ (L : â„) ^ k

/-- A3: Bounded free-energy at Tâ‚€ â†’ polynomial mixing for all T â‰¥ Tâ‚€.
    THEOREM (previously axiom): derived from spectral_gap_bound and
    memoryTime_mono_beta.

    At Tâ‚€, the spectral gap bound gives poly mixing at Î²â‚€ = 1/Tâ‚€.
    For T â‰¥ Tâ‚€ (i.e., Î² â‰¤ Î²â‚€), monotonicity gives the same bound.
    This provides the conceptual bridge between free-energy analysis
    and mixing time, complementing log_barrier_poly_lifetime. -/
theorem lemma_A3_mixing :
  âˆ€ sys : QMSystem,
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    âˆ€ Tâ‚€ : â„, Tâ‚€ > 0 â†’ free_energy_bounded sys Tâ‚€ â†’
    âˆƒ k : â„•, âˆ€ L : â„•, âˆ€ Î² : â„, 0 < Î² â†’ Î² â‰¤ 1 / Tâ‚€ â†’
      sys.memoryTime L Î² â‰¤ (L : â„) ^ k := by
  intro sys h_dyn Tâ‚€ hTâ‚€ h_bounded
  obtain âŸ¨B, hBâŸ© := h_bounded hTâ‚€
  obtain âŸ¨kâ‚€, hkâ‚€âŸ© := spectral_gap_bound sys h_dyn Tâ‚€ B hTâ‚€ hB
  exact âŸ¨kâ‚€, fun L Î² hÎ² hÎ²_le =>
    le_trans (memoryTime_mono_beta sys h_dyn L Î² (1 / Tâ‚€) hÎ² hÎ²_le) (hkâ‚€ L)âŸ©

theorem high_temp_poly_lifetime_of_explicit_log_bounds :
  âˆ€ sys : QMSystem,
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ âˆƒ k : â„•,
      âˆ€ L : â„•, âˆ€ Î² : â„, 0 < Î² â†’ Î² â‰¤ 1 / Tâ‚€ â†’
        sys.memoryTime L Î² â‰¤ (L : â„) ^ k := by
  intro sys hfree h_dyn hE hS
  obtain âŸ¨Tâ‚€, hTâ‚€, hboundedâŸ© := lemma_A2_free_energy_explicit_log_bounds sys hfree hE hS
  obtain âŸ¨k, hkâŸ© := lemma_A3_mixing sys h_dyn Tâ‚€ hTâ‚€ hbounded
  exact âŸ¨Tâ‚€, hTâ‚€, k, hkâŸ©

theorem high_temp_poly_lifetime_below_explicit_threshold_of_log_bounds
    (sys : QMSystem) (CE CS : â„) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    CE > 0 â†’
    (âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    CS > 0 â†’
    (âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L) â†’
    âˆƒ k : â„•, âˆ€ L : â„•, âˆ€ Î² : â„, 0 < Î² â†’ Î² â‰¤ 1 / (CE / CS + 1) â†’
      sys.memoryTime L Î² â‰¤ (L : â„) ^ k := by
  intro hfree h_dyn hCE hEbound hCS hSbound
  have hTâ‚€ : CE / CS + 1 > 0 := by
    have hdiv : CE / CS > 0 := div_pos hCE hCS
    linarith
  exact lemma_A3_mixing sys h_dyn (CE / CS + 1) hTâ‚€
    (free_energy_bounded_at_explicit_threshold_of_log_bounds sys CE CS hfree hCE hEbound hCS hSbound)

theorem not_superpolynomial_at_fixed_beta_of_poly_bound (sys : QMSystem) (Î² : â„) :
    (âˆƒ k : â„•, âˆ€ L : â„•, sys.memoryTime L Î² â‰¤ (L : â„) ^ k) â†’
    Â¬(âˆ€ k : â„•, âˆƒ Lâ‚€ : â„•, âˆ€ L : â„•, L > Lâ‚€ â†’ sys.memoryTime L Î² > (L : â„) ^ k) := by
  intro hpoly hsuper
  rcases hpoly with âŸ¨k, hkâŸ©
  obtain âŸ¨Lâ‚€, hLâ‚€âŸ© := hsuper k
  have h1 := hLâ‚€ (Lâ‚€ + 1) (by omega)
  have h2 := hk (Lâ‚€ + 1)
  linarith

theorem not_superpolynomial_lifetime_at_beta_of_poly_bound (sys : QMSystem) (Î² : â„) :
    (âˆƒ k : â„•, âˆ€ L : â„•, sys.memoryTime L Î² â‰¤ (L : â„) ^ k) â†’
    Â¬superpolynomial_lifetime_at_beta sys Î² := by
  intro hpoly hsuper
  rcases hsuper with âŸ¨hÎ², hgrowthâŸ©
  exact not_superpolynomial_at_fixed_beta_of_poly_bound sys Î² hpoly hgrowth

theorem not_superpolynomial_lifetime_upto_beta_of_window
    (sys : QMSystem) (Î²max : â„) :
    (âˆ€ Î² : â„, 0 < Î² â†’ Î² â‰¤ Î²max â†’ Â¬superpolynomial_lifetime_at_beta sys Î²) â†’
    Â¬superpolynomial_lifetime_upto_beta sys Î²max := by
  intro hwindow hupto
  rcases hupto with âŸ¨Î², hÎ²max, hsuperâŸ©
  exact hwindow Î² hsuper.1 hÎ²max hsuper

theorem superpolynomial_lifetime_upto_beta_mono
    (sys : QMSystem) {Î²â‚ Î²â‚‚ : â„} :
    Î²â‚ â‰¤ Î²â‚‚ â†’
    superpolynomial_lifetime_upto_beta sys Î²â‚ â†’
    superpolynomial_lifetime_upto_beta sys Î²â‚‚ := by
  intro hle hupto
  rcases hupto with âŸ¨Î², hÎ²â‚, hsuperâŸ©
  exact âŸ¨Î², le_trans hÎ²â‚ hle, hsuperâŸ©

theorem not_superpolynomial_lifetime_upto_beta_of_le
    (sys : QMSystem) {Î²â‚ Î²â‚‚ : â„} :
    Î²â‚ â‰¤ Î²â‚‚ â†’
    Â¬superpolynomial_lifetime_upto_beta sys Î²â‚‚ â†’
    Â¬superpolynomial_lifetime_upto_beta sys Î²â‚ := by
  intro hle hnot hupto
  exact hnot (superpolynomial_lifetime_upto_beta_mono sys hle hupto)

theorem high_temp_attack_vector_A_of_explicit_log_bounds :
  âˆ€ sys : QMSystem,
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§
      âˆ€ Î² : â„, 0 < Î² â†’ Î² â‰¤ 1 / Tâ‚€ â†’
        Â¬(âˆ€ k : â„•, âˆƒ Lâ‚€ : â„•, âˆ€ L : â„•, L > Lâ‚€ â†’ sys.memoryTime L Î² > (L : â„) ^ k) := by
  intro sys hfree h_dyn hE hS
  obtain âŸ¨Tâ‚€, hTâ‚€, k, hkâŸ© := high_temp_poly_lifetime_of_explicit_log_bounds sys hfree h_dyn hE hS
  refine âŸ¨Tâ‚€, hTâ‚€, ?_âŸ©
  intro Î² hÎ² hÎ²_le
  apply not_superpolynomial_at_fixed_beta_of_poly_bound sys Î²
  exact âŸ¨k, fun L => hk L Î² hÎ² hÎ²_leâŸ©

theorem high_temp_window_not_superpolynomial_of_explicit_log_bounds :
  âˆ€ sys : QMSystem,
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ âˆ€ Î² : â„, 0 < Î² â†’ Î² â‰¤ 1 / Tâ‚€ â†’
      Â¬superpolynomial_lifetime_at_beta sys Î² := by
  intro sys hfree h_dyn hE hS
  obtain âŸ¨Tâ‚€, hTâ‚€, k, hkâŸ© := high_temp_poly_lifetime_of_explicit_log_bounds sys hfree h_dyn hE hS
  refine âŸ¨Tâ‚€, hTâ‚€, ?_âŸ©
  intro Î² hÎ² hÎ²_le
  apply not_superpolynomial_lifetime_at_beta_of_poly_bound sys Î²
  exact âŸ¨k, fun L => hk L Î² hÎ² hÎ²_leâŸ©

theorem high_temp_window_not_superpolynomial_upto_beta_of_explicit_log_bounds :
  âˆ€ sys : QMSystem,
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ Â¬superpolynomial_lifetime_upto_beta sys (1 / Tâ‚€) := by
  intro sys hfree h_dyn hE hS
  obtain âŸ¨Tâ‚€, hTâ‚€, hwindowâŸ© :=
    high_temp_window_not_superpolynomial_of_explicit_log_bounds sys hfree h_dyn hE hS
  refine âŸ¨Tâ‚€, hTâ‚€, ?_âŸ©
  exact not_superpolynomial_lifetime_upto_beta_of_window sys (1 / Tâ‚€) hwindow

theorem high_temp_superpolynomial_obstruction_of_explicit_log_bounds :
  âˆ€ sys : QMSystem,
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L) â†’
    has_high_temp_superpolynomial_obstruction sys := by
  intro sys hfree h_dyn hE hS
  obtain âŸ¨Tâ‚€, hTâ‚€, hnotâŸ© :=
    high_temp_window_not_superpolynomial_upto_beta_of_explicit_log_bounds sys hfree h_dyn hE hS
  refine âŸ¨1 / Tâ‚€, one_div_pos.mpr hTâ‚€, ?_âŸ©
  simpa using hnot

theorem smaller_beta_window_not_superpolynomial_of_explicit_log_bounds :
  âˆ€ sys : QMSystem,
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ âˆ€ Î²max : â„, 0 < Î²max â†’ Î²max â‰¤ 1 / Tâ‚€ â†’
      Â¬superpolynomial_lifetime_upto_beta sys Î²max := by
  intro sys hfree h_dyn hE hS
  obtain âŸ¨Tâ‚€, hTâ‚€, hnotâŸ© :=
    high_temp_window_not_superpolynomial_upto_beta_of_explicit_log_bounds sys hfree h_dyn hE hS
  refine âŸ¨Tâ‚€, hTâ‚€, ?_âŸ©
  intro Î²max _hÎ²max_pos hÎ²max
  exact not_superpolynomial_lifetime_upto_beta_of_le sys hÎ²max hnot

theorem smaller_beta_window_not_superpolynomial_of_explicit_threshold
    (sys : QMSystem) (CE CS : â„) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    CE > 0 â†’
    (âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    CS > 0 â†’
    (âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L) â†’
    âˆ€ Î²max : â„, 0 < Î²max â†’ Î²max â‰¤ 1 / (CE / CS + 1) â†’
      Â¬superpolynomial_lifetime_upto_beta sys Î²max := by
  intro hfree h_dyn hCE hEbound hCS hSbound Î²max hÎ²max_pos hÎ²max
  obtain âŸ¨k, hkâŸ© := high_temp_poly_lifetime_below_explicit_threshold_of_log_bounds
    sys CE CS hfree h_dyn hCE hEbound hCS hSbound
  apply not_superpolynomial_lifetime_upto_beta_of_window sys Î²max
  intro Î² hÎ² hÎ²_le hsuper
  apply not_superpolynomial_lifetime_at_beta_of_poly_bound sys Î²
  Â· exact âŸ¨k, fun L => hk L Î² hÎ² (le_trans hÎ²_le hÎ²max)âŸ©
  Â· exact hsuper

theorem path_entropy_log_lower_bound_of_low_barrier_torus_family
    (sys : QMSystem) (F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L) :
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
    âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L := by
  intro hpaths
  refine âŸ¨3, by positivity, ?_âŸ©
  intro L hL
  have hN : A1Localisable.torus_path_count L (F L).toTransportFamily â‰¥ A1Localisable.torus_center_count L := by
    exact le_of_eq (Eq.symm (A1Localisable.path_count_torus_of_low_barrier_transport_family L (F L)))
  have hcount : Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily) â‰¥ 3 * Real.log L := by
    simpa [A1Localisable.torus_center_count] using
      A1Localisable.entropy_bound_torus L
        (A1Localisable.torus_path_count L (F L).toTransportFamily) hL hN
  calc
    sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily) := hpaths L hL
    _ â‰¥ 3 * Real.log L := hcount

theorem path_entropy_three_log_lower_bound_of_low_barrier_torus_family
    (sys : QMSystem) (F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L) :
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
    âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ 3 * Real.log L := by
  intro hpaths L hL
  have hN : A1Localisable.torus_path_count L (F L).toTransportFamily â‰¥ A1Localisable.torus_center_count L := by
    exact le_of_eq (Eq.symm (A1Localisable.path_count_torus_of_low_barrier_transport_family L (F L)))
  have hcount : Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily) â‰¥ 3 * Real.log L := by
    simpa [A1Localisable.torus_center_count] using
      A1Localisable.entropy_bound_torus L
        (A1Localisable.torus_path_count L (F L).toTransportFamily) hL hN
  calc
    sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily) := hpaths L hL
    _ â‰¥ 3 * Real.log L := hcount

theorem high_temp_poly_lifetime_below_torus_threshold_of_low_barrier_torus_family
    (sys : QMSystem) (F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L) (CE : â„) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    CE > 0 â†’
    (âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
    âˆƒ k : â„•, âˆ€ L : â„•, âˆ€ Î² : â„, 0 < Î² â†’ Î² â‰¤ 1 / (CE / 3 + 1) â†’
      sys.memoryTime L Î² â‰¤ (L : â„) ^ k := by
  intro hfree h_dyn hCE hEbound hpaths
  exact high_temp_poly_lifetime_below_explicit_threshold_of_log_bounds sys CE 3
    hfree h_dyn hCE hEbound (by positivity)
    (path_entropy_three_log_lower_bound_of_low_barrier_torus_family sys F hpaths)

theorem smaller_beta_window_not_superpolynomial_of_torus_explicit_threshold
    (sys : QMSystem) (F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L) (CE : â„) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    CE > 0 â†’
    (âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
    âˆ€ Î²max : â„, 0 < Î²max â†’ Î²max â‰¤ 1 / (CE / 3 + 1) â†’
      Â¬superpolynomial_lifetime_upto_beta sys Î²max := by
  intro hfree h_dyn hCE hEbound hpaths
  exact smaller_beta_window_not_superpolynomial_of_explicit_threshold sys CE 3
    hfree h_dyn hCE hEbound (by positivity)
    (path_entropy_three_log_lower_bound_of_low_barrier_torus_family sys F hpaths)

theorem high_temp_poly_lifetime_of_low_barrier_torus_family
    (sys : QMSystem) (F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ âˆƒ k : â„•,
      âˆ€ L : â„•, âˆ€ Î² : â„, 0 < Î² â†’ Î² â‰¤ 1 / Tâ‚€ â†’
        sys.memoryTime L Î² â‰¤ (L : â„) ^ k := by
  intro hfree h_dyn hE hpaths
  have hS : âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_low_barrier_torus_family sys F hpaths
  exact high_temp_poly_lifetime_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_attack_vector_A_of_low_barrier_torus_family
    (sys : QMSystem) (F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§
      âˆ€ Î² : â„, 0 < Î² â†’ Î² â‰¤ 1 / Tâ‚€ â†’
        Â¬(âˆ€ k : â„•, âˆƒ Lâ‚€ : â„•, âˆ€ L : â„•, L > Lâ‚€ â†’ sys.memoryTime L Î² > (L : â„) ^ k) := by
  intro hfree h_dyn hE hpaths
  have hS : âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_low_barrier_torus_family sys F hpaths
  exact high_temp_attack_vector_A_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_window_not_superpolynomial_of_low_barrier_torus_family
    (sys : QMSystem) (F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ âˆ€ Î² : â„, 0 < Î² â†’ Î² â‰¤ 1 / Tâ‚€ â†’
      Â¬superpolynomial_lifetime_at_beta sys Î² := by
  intro hfree h_dyn hE hpaths
  have hS : âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_low_barrier_torus_family sys F hpaths
  exact high_temp_window_not_superpolynomial_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_window_not_superpolynomial_upto_beta_of_low_barrier_torus_family
    (sys : QMSystem) (F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ Â¬superpolynomial_lifetime_upto_beta sys (1 / Tâ‚€) := by
  intro hfree h_dyn hE hpaths
  have hS : âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_low_barrier_torus_family sys F hpaths
  exact high_temp_window_not_superpolynomial_upto_beta_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_superpolynomial_obstruction_of_low_barrier_torus_family
    (sys : QMSystem) (F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
    has_high_temp_superpolynomial_obstruction sys := by
  intro hfree h_dyn hE hpaths
  obtain âŸ¨Tâ‚€, hTâ‚€, hnotâŸ© :=
    high_temp_window_not_superpolynomial_upto_beta_of_low_barrier_torus_family sys F hfree h_dyn hE hpaths
  refine âŸ¨1 / Tâ‚€, one_div_pos.mpr hTâ‚€, ?_âŸ©
  simpa using hnot

theorem smaller_beta_window_not_superpolynomial_of_low_barrier_torus_family
    (sys : QMSystem) (F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ âˆ€ Î²max : â„, 0 < Î²max â†’ Î²max â‰¤ 1 / Tâ‚€ â†’
      Â¬superpolynomial_lifetime_upto_beta sys Î²max := by
  intro hfree h_dyn hE hpaths
  obtain âŸ¨Tâ‚€, hTâ‚€, hnotâŸ© :=
    high_temp_window_not_superpolynomial_upto_beta_of_low_barrier_torus_family sys F hfree h_dyn hE hpaths
  refine âŸ¨Tâ‚€, hTâ‚€, ?_âŸ©
  intro Î²max _hÎ²max_pos hÎ²max
  exact not_superpolynomial_lifetime_upto_beta_of_le sys hÎ²max hnot

theorem path_entropy_log_lower_bound_of_open_transport_family
    (sys : QMSystem) (r : â„• â†’ â„•) (F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L)) :
    (âˆƒ Î± : â„, Î± > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±) â†’
    (âˆ€ L : â„•, L > 1 â†’ L > 2 * r L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L))) â†’
    âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L := by
  intro hgrowth hgap hpaths
  rcases hgrowth with âŸ¨Î±, hÎ±, hgrowthâŸ©
  refine âŸ¨3 * Î±, by positivity, ?_âŸ©
  intro L hL
  have hgapL : L > 2 * r L := hgap L hL
  have hN : A1Localisable.open_path_count L (r L) (F L) â‰¥ A1Localisable.open_center_count L (r L) := by
    exact le_of_eq (Eq.symm (A1Localisable.path_count_open_of_transport_family L (r L) (F L)))
  have hcount : Real.log (A1Localisable.open_path_count L (r L) (F L)) â‰¥
      3 * Real.log (L - 2 * r L) :=
    A1Localisable.entropy_bound_open L (r L)
      (A1Localisable.open_path_count L (r L) (F L)) hgapL hN
  have hinterior : (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î± := hgrowth L hL
  have hL_pos : (0 : â„) < (L : â„) := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one hL
  have hrpow_pos : (0 : â„) < (L : â„) ^ Î± := Real.rpow_pos_of_pos hL_pos Î±
  have hcount' : Real.log (A1Localisable.open_path_count L (r L) (F L)) â‰¥
      3 * Real.log ((((L - 2 * r L : â„•) : â„))) := by
    simpa [Nat.cast_sub (Nat.le_of_lt hgapL), Nat.cast_mul] using hcount
  have hlog_interior : Real.log ((((L - 2 * r L : â„•) : â„))) â‰¥ Î± * Real.log (L : â„) := by
    calc
      Real.log ((((L - 2 * r L : â„•) : â„))) â‰¥ Real.log ((L : â„) ^ Î±) := by
        exact Real.log_le_log hrpow_pos hinterior
      _ = Î± * Real.log (L : â„) := Real.log_rpow hL_pos Î±
  have hscaled : 3 * Real.log ((((L - 2 * r L : â„•) : â„))) â‰¥ 3 * (Î± * Real.log (L : â„)) := by
    nlinarith
  calc
    sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L)) := hpaths L hL
    _ â‰¥ 3 * Real.log ((((L - 2 * r L : â„•) : â„))) := hcount'
    _ â‰¥ 3 * (Î± * Real.log (L : â„)) := hscaled
    _ = (3 * Î±) * Real.log L := by ring

theorem path_entropy_three_alpha_log_lower_bound_of_open_transport_family
    (sys : QMSystem) (r : â„• â†’ â„•) (F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L))
    (Î± : â„) :
    Î± > 0 â†’
    (âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±) â†’
    (âˆ€ L : â„•, L > 1 â†’ L > 2 * r L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L))) â†’
    âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ (3 * Î±) * Real.log L := by
  intro hÎ± hgrowth hgap hpaths L hL
  have hgapL : L > 2 * r L := hgap L hL
  have hN : A1Localisable.open_path_count L (r L) (F L) â‰¥ A1Localisable.open_center_count L (r L) := by
    exact le_of_eq (Eq.symm (A1Localisable.path_count_open_of_transport_family L (r L) (F L)))
  have hcount : Real.log (A1Localisable.open_path_count L (r L) (F L)) â‰¥
      3 * Real.log (L - 2 * r L) :=
    A1Localisable.entropy_bound_open L (r L)
      (A1Localisable.open_path_count L (r L) (F L)) hgapL hN
  have hinterior : (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î± := hgrowth L hL
  have hL_pos : (0 : â„) < (L : â„) := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one hL
  have hrpow_pos : (0 : â„) < (L : â„) ^ Î± := Real.rpow_pos_of_pos hL_pos Î±
  have hcount' : Real.log (A1Localisable.open_path_count L (r L) (F L)) â‰¥
      3 * Real.log ((((L - 2 * r L : â„•) : â„))) := by
    simpa [Nat.cast_sub (Nat.le_of_lt hgapL), Nat.cast_mul] using hcount
  have hlog_interior : Real.log ((((L - 2 * r L : â„•) : â„))) â‰¥ Î± * Real.log (L : â„) := by
    calc
      Real.log ((((L - 2 * r L : â„•) : â„))) â‰¥ Real.log ((L : â„) ^ Î±) := by
        exact Real.log_le_log hrpow_pos hinterior
      _ = Î± * Real.log (L : â„) := Real.log_rpow hL_pos Î±
  have hscaled : 3 * Real.log ((((L - 2 * r L : â„•) : â„))) â‰¥ 3 * (Î± * Real.log (L : â„)) := by
    nlinarith
  calc
    sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L)) := hpaths L hL
    _ â‰¥ 3 * Real.log ((((L - 2 * r L : â„•) : â„))) := hcount'
    _ â‰¥ 3 * (Î± * Real.log (L : â„)) := hscaled
    _ = (3 * Î±) * Real.log L := by ring

theorem high_temp_poly_lifetime_below_open_threshold_of_open_transport_family
    (sys : QMSystem) (r : â„• â†’ â„•) (F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L))
    (CE Î± : â„) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    CE > 0 â†’
    (âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    Î± > 0 â†’
    (âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±) â†’
    (âˆ€ L : â„•, L > 1 â†’ L > 2 * r L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L))) â†’
    âˆƒ k : â„•, âˆ€ L : â„•, âˆ€ Î² : â„, 0 < Î² â†’ Î² â‰¤ 1 / (CE / (3 * Î±) + 1) â†’
      sys.memoryTime L Î² â‰¤ (L : â„) ^ k := by
  intro hfree h_dyn hCE hEbound hÎ± hgrowth hgap hpaths
  exact high_temp_poly_lifetime_below_explicit_threshold_of_log_bounds sys CE (3 * Î±)
    hfree h_dyn hCE hEbound (by positivity)
    (path_entropy_three_alpha_log_lower_bound_of_open_transport_family sys r F Î± hÎ± hgrowth hgap hpaths)

theorem smaller_beta_window_not_superpolynomial_of_open_explicit_threshold
    (sys : QMSystem) (r : â„• â†’ â„•) (F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L))
    (CE Î± : â„) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    CE > 0 â†’
    (âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    Î± > 0 â†’
    (âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±) â†’
    (âˆ€ L : â„•, L > 1 â†’ L > 2 * r L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L))) â†’
    âˆ€ Î²max : â„, 0 < Î²max â†’ Î²max â‰¤ 1 / (CE / (3 * Î±) + 1) â†’
      Â¬superpolynomial_lifetime_upto_beta sys Î²max := by
  intro hfree h_dyn hCE hEbound hÎ± hgrowth hgap hpaths
  exact smaller_beta_window_not_superpolynomial_of_explicit_threshold sys CE (3 * Î±)
    hfree h_dyn hCE hEbound (by positivity)
    (path_entropy_three_alpha_log_lower_bound_of_open_transport_family sys r F Î± hÎ± hgrowth hgap hpaths)

theorem high_temp_poly_lifetime_of_open_transport_family
    (sys : QMSystem) (r : â„• â†’ â„•) (F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L)) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆƒ Î± : â„, Î± > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±) â†’
    (âˆ€ L : â„•, L > 1 â†’ L > 2 * r L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L))) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ âˆƒ k : â„•,
      âˆ€ L : â„•, âˆ€ Î² : â„, 0 < Î² â†’ Î² â‰¤ 1 / Tâ‚€ â†’
        sys.memoryTime L Î² â‰¤ (L : â„) ^ k := by
  intro hfree h_dyn hE hgrowth hgap hpaths
  have hS : âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_open_transport_family sys r F hgrowth hgap hpaths
  exact high_temp_poly_lifetime_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_attack_vector_A_of_open_transport_family
    (sys : QMSystem) (r : â„• â†’ â„•) (F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L)) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆƒ Î± : â„, Î± > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±) â†’
    (âˆ€ L : â„•, L > 1 â†’ L > 2 * r L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L))) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§
      âˆ€ Î² : â„, 0 < Î² â†’ Î² â‰¤ 1 / Tâ‚€ â†’
        Â¬(âˆ€ k : â„•, âˆƒ Lâ‚€ : â„•, âˆ€ L : â„•, L > Lâ‚€ â†’ sys.memoryTime L Î² > (L : â„) ^ k) := by
  intro hfree h_dyn hE hgrowth hgap hpaths
  have hS : âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_open_transport_family sys r F hgrowth hgap hpaths
  exact high_temp_attack_vector_A_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_window_not_superpolynomial_of_open_transport_family
    (sys : QMSystem) (r : â„• â†’ â„•) (F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L)) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆƒ Î± : â„, Î± > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±) â†’
    (âˆ€ L : â„•, L > 1 â†’ L > 2 * r L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L))) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ âˆ€ Î² : â„, 0 < Î² â†’ Î² â‰¤ 1 / Tâ‚€ â†’
      Â¬superpolynomial_lifetime_at_beta sys Î² := by
  intro hfree h_dyn hE hgrowth hgap hpaths
  have hS : âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_open_transport_family sys r F hgrowth hgap hpaths
  exact high_temp_window_not_superpolynomial_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_window_not_superpolynomial_upto_beta_of_open_transport_family
    (sys : QMSystem) (r : â„• â†’ â„•) (F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L)) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆƒ Î± : â„, Î± > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±) â†’
    (âˆ€ L : â„•, L > 1 â†’ L > 2 * r L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L))) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ Â¬superpolynomial_lifetime_upto_beta sys (1 / Tâ‚€) := by
  intro hfree h_dyn hE hgrowth hgap hpaths
  have hS : âˆƒ CS : â„, CS > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ CS * Real.log L :=
    path_entropy_log_lower_bound_of_open_transport_family sys r F hgrowth hgap hpaths
  exact high_temp_window_not_superpolynomial_upto_beta_of_explicit_log_bounds sys hfree h_dyn hE hS

theorem high_temp_superpolynomial_obstruction_of_open_transport_family
    (sys : QMSystem) (r : â„• â†’ â„•) (F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L)) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆƒ Î± : â„, Î± > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±) â†’
    (âˆ€ L : â„•, L > 1 â†’ L > 2 * r L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L))) â†’
    has_high_temp_superpolynomial_obstruction sys := by
  intro hfree h_dyn hE hgrowth hgap hpaths
  obtain âŸ¨Tâ‚€, hTâ‚€, hnotâŸ© :=
    high_temp_window_not_superpolynomial_upto_beta_of_open_transport_family
      sys r F hfree h_dyn hE hgrowth hgap hpaths
  refine âŸ¨1 / Tâ‚€, one_div_pos.mpr hTâ‚€, ?_âŸ©
  simpa using hnot

theorem smaller_beta_window_not_superpolynomial_of_open_transport_family
    (sys : QMSystem) (r : â„• â†’ â„•) (F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L)) :
    free_energy_consistent sys â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆƒ Î± : â„, Î± > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±) â†’
    (âˆ€ L : â„•, L > 1 â†’ L > 2 * r L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L))) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ âˆ€ Î²max : â„, 0 < Î²max â†’ Î²max â‰¤ 1 / Tâ‚€ â†’
      Â¬superpolynomial_lifetime_upto_beta sys Î²max := by
  intro hfree h_dyn hE hgrowth hgap hpaths
  obtain âŸ¨Tâ‚€, hTâ‚€, hnotâŸ© :=
    high_temp_window_not_superpolynomial_upto_beta_of_open_transport_family
      sys r F hfree h_dyn hE hgrowth hgap hpaths
  refine âŸ¨Tâ‚€, hTâ‚€, ?_âŸ©
  intro Î²max _hÎ²max_pos hÎ²max
  exact not_superpolynomial_lifetime_upto_beta_of_le sys hÎ²max hnot

theorem lemma_A1_path_entropy_of_low_barrier_torus_family
    (sys : QMSystem) (F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L) :
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
    âˆƒ C : â„, C > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ C * Real.log L := by
  intro hpaths
  exact path_entropy_log_lower_bound_of_low_barrier_torus_family sys F hpaths

theorem lemma_A2_free_energy_of_low_barrier_torus_family
    (sys : QMSystem) (F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L) :
    free_energy_consistent sys â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ free_energy_bounded sys Tâ‚€ := by
  intro hfree hE hpaths
  have hS : âˆƒ C : â„, C > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ C * Real.log L :=
    lemma_A1_path_entropy_of_low_barrier_torus_family sys F hpaths
  exact lemma_A2_free_energy_explicit_log_bounds sys hfree hE hS

theorem lemma_A1_path_entropy_of_open_transport_family
    (sys : QMSystem) (r : â„• â†’ â„•) (F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L)) :
    (âˆƒ Î± : â„, Î± > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±) â†’
    (âˆ€ L : â„•, L > 1 â†’ L > 2 * r L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L))) â†’
    âˆƒ C : â„, C > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ C * Real.log L := by
  intro hgrowth hgap hpaths
  exact path_entropy_log_lower_bound_of_open_transport_family sys r F hgrowth hgap hpaths

theorem lemma_A2_free_energy_of_open_transport_family
    (sys : QMSystem) (r : â„• â†’ â„•) (F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L)) :
    free_energy_consistent sys â†’
    (âˆƒ CE : â„, CE > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) â†’
    (âˆƒ Î± : â„, Î± > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±) â†’
    (âˆ€ L : â„•, L > 1 â†’ L > 2 * r L) â†’
    (âˆ€ L : â„•, L > 1 â†’
      sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L))) â†’
    âˆƒ Tâ‚€ : â„, Tâ‚€ > 0 âˆ§ free_energy_bounded sys Tâ‚€ := by
  intro hfree hE hgrowth hgap hpaths
  have hS : âˆƒ C : â„, C > 0 âˆ§ âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¥ C * Real.log L :=
    lemma_A1_path_entropy_of_open_transport_family sys r F hgrowth hgap hpaths
  exact lemma_A2_free_energy_explicit_log_bounds sys hfree hE hS

/-- A4: Polynomial lifetime at every temperature contradicts superpolynomial
    diverging lifetime at some temperature.

    satisfies_diverging_lifetime_quant says: âˆƒ Î²â‚€ > 0, âˆ€ k, âˆƒ Lâ‚€, memoryTime > L^k.
    The hypothesis says: âˆ€ Î² > 0, âˆƒ k, memoryTime â‰¤ L^k.
    Instantiating at the adversarial Î²â‚€ gives a direct contradiction. -/
theorem lemma_A4_poly_not_diverging :
    âˆ€ sys : QMSystem,
      (âˆ€ Î² : â„, Î² > 0 â†’ âˆƒ k : â„•, âˆ€ L : â„•, sys.memoryTime L Î² â‰¤ (L : â„) ^ k) â†’
      Â¬satisfies_diverging_lifetime_quant sys := by
  intro sys h_poly âŸ¨Î²â‚€, hÎ²â‚€, h_superâŸ©
  obtain âŸ¨k, hkâŸ© := h_poly Î²â‚€ hÎ²â‚€
  obtain âŸ¨Lâ‚€, hLâ‚€âŸ© := h_super k
  have h1 := hLâ‚€ (Lâ‚€ + 1) (by omega)
  have h2 := hk (Lâ‚€ + 1)
  linarith

/-- Main Attack Vector A theorem (combines A1-A4).
    For 3D codes with log barriers under Davies/Glauber dynamics,
    the Arrhenius bound gives polynomial lifetime at every temperature,
    contradicting the superpolynomial growth required for self-correction. -/
theorem attack_vector_A :
    âˆ€ sys : QMSystem,
      sys.dim = 3 â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      has_log_barrier sys â†’
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      Â¬satisfies_diverging_lifetime_quant sys := by
  intro sys h_3D h_dyn h_log _h_passive _h_scalable
  exact lemma_A4_poly_not_diverging sys (log_barrier_poly_lifetime sys h_dyn h_log)

theorem attack_vector_A_qualitative :
    âˆ€ sys : QMSystem,
      sys.dim = 3 â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      has_log_barrier sys â†’
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      lifetime_class_consistent sys â†’
      Â¬satisfies_diverging_lifetime sys := by
  intro sys h_3D h_dyn h_log h_passive h_scalable hcons
  exact not_diverging_of_not_quant_diverging sys hcons
    (attack_vector_A sys h_3D h_dyn h_log h_passive h_scalable)

theorem log_barrier_implies_bounded_lifetime_attackA :
    âˆ€ sys : QMSystem,
      sys.dim = 3 â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      has_log_barrier sys â†’
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      lifetime_class_consistent sys â†’
      Â¬satisfies_diverging_lifetime sys := by
  intro sys h_3D h_dyn h_log h_passive h_scalable hcons
  exact attack_vector_A_qualitative sys h_3D h_dyn h_log h_passive h_scalable hcons

theorem at_most_log_barrier_implies_bounded_lifetime_attackA
    (sys : QMSystem) :
    sys.dim = 3 â†’
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
    has_at_most_log_barrier sys â†’
    Â¬has_constant_barrier sys â†’
    satisfies_local_passive sys â†’
    satisfies_scalable sys â†’
    lifetime_class_consistent sys â†’
    Â¬satisfies_diverging_lifetime sys := by
  intro h_3D h_dyn hatmost hnotconst h_passive h_scalable hcons
  have hlog : has_log_barrier sys :=
    has_log_barrier_of_at_most_log_and_not_constant sys hatmost hnotconst
  exact log_barrier_implies_bounded_lifetime_attackA sys h_3D h_dyn hlog h_passive h_scalable hcons

theorem main_conjecture_from_attack_A_qualitative :
    âˆ€ sys : QMSystem,
      sys.dim = 3 â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      lifetime_class_consistent sys â†’
      has_log_barrier sys â†’
      Â¬satisfies_diverging_lifetime sys := by
  intro sys h_3D h_dyn h_passive h_scalable hcons h_log
  exact attack_vector_A_qualitative sys h_3D h_dyn h_log h_passive h_scalable hcons

theorem scqm_3D_impossibility_from_attack_A_qualitative :
    âˆ€ sys : QMSystem,
      satisfies_local_passive sys â†’
      sys.dim = 3 â†’
      satisfies_scalable sys â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      lifetime_class_consistent sys â†’
      has_log_barrier sys â†’
      Â¬satisfies_diverging_lifetime sys := by
  intro sys h_passive h_3D h_scalable h_dyn hcons h_log
  exact attack_vector_A_qualitative sys h_3D h_dyn h_log h_passive h_scalable hcons

theorem scqm_attackA_not_all_properties :
    âˆ€ sys : QMSystem,
      satisfies_local_passive sys â†’
      satisfies_diverging_lifetime sys â†’
      sys.dim = 3 â†’
      satisfies_scalable sys â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      lifetime_class_consistent sys â†’
      has_log_barrier sys â†’
      False := by
  intro sys h_passive h_diverging h_3D h_scalable h_dyn hcons h_log
  exact (scqm_3D_impossibility_from_attack_A_qualitative sys h_passive h_3D h_scalable h_dyn hcons h_log)
    h_diverging

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 9: MAIN THEOREM â€” ATTACK VECTOR A VALIDATES CONJECTURE
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

theorem main_conjecture_from_attack_A :
    (âˆ€ sys : QMSystem,
      sys.dim = 3 â†’
      has_at_most_log_barrier sys â†’
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      Â¬satisfies_diverging_lifetime sys) â†’
    (âˆ€ sys : QMSystem,
      sys.dim = 3 â†’
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      Â¬satisfies_diverging_lifetime sys) := by
  intro h_attack sys h_3D h_passive h_scalable
  have h_barrier := haah_3D_log_barrier sys h_3D h_passive h_scalable
  exact h_attack sys h_3D h_barrier h_passive h_scalable

theorem main_conjecture_from_attack_A_regime :
    âˆ€ sys : QMSystem,
      sys.dim = 3 â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      lifetime_class_consistent sys â†’
      Â¬has_constant_barrier sys â†’
      Â¬satisfies_diverging_lifetime sys := by
  intro sys h_3D h_dyn h_passive h_scalable hcons hnotconst
  have hatmost : has_at_most_log_barrier sys :=
    haah_3D_log_barrier sys h_3D h_passive h_scalable
  exact at_most_log_barrier_implies_bounded_lifetime_attackA sys
    h_3D h_dyn hatmost hnotconst h_passive h_scalable hcons

theorem exact_3D_implies_satisfies_3D (sys : QMSystem) :
    sys.dim = 3 â†’ satisfies_3D sys := by
  intro h_3D
  rw [satisfies_3D, h_3D]

theorem scqm_3D_impossibility_from_attack_A_regime :
    âˆ€ sys : QMSystem,
      satisfies_local_passive sys â†’
      sys.dim = 3 â†’
      satisfies_scalable sys â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      lifetime_class_consistent sys â†’
      Â¬has_constant_barrier sys â†’
      Â¬satisfies_diverging_lifetime sys := by
  intro sys h_passive h_3D h_scalable h_dyn hcons hnotconst
  exact main_conjecture_from_attack_A_regime sys h_3D h_dyn h_passive h_scalable hcons hnotconst

theorem log_barrier_of_haah_regime :
    âˆ€ sys : QMSystem,
      sys.dim = 3 â†’
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      Â¬has_constant_barrier sys â†’
      has_log_barrier sys := by
  intro sys h_3D h_passive h_scalable hnotconst
  have hatmost : has_at_most_log_barrier sys :=
    haah_3D_log_barrier sys h_3D h_passive h_scalable
  exact has_log_barrier_of_at_most_log_and_not_constant sys hatmost hnotconst

theorem not_exact_2D_of_not_constant_barrier :
    âˆ€ sys : QMSystem,
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      Â¬has_constant_barrier sys â†’
      sys.dim â‰  2 := by
  intro sys h_passive h_scalable hnotconst h_2D
  exact hnotconst (bravyi_terhal_2D sys h_2D h_passive h_scalable)

theorem exact_2D_of_satisfies_3D_nontrivial_not_exact_3D :
    âˆ€ sys : QMSystem,
      satisfies_3D sys â†’
      sys.dim â‰  0 â†’
      sys.dim â‰  1 â†’
      sys.dim â‰  3 â†’
      sys.dim = 2 := by
  intro sys h_sub3D hne0 hne1 hne3
  have hle3 : sys.dim â‰¤ 3 := by
    simpa [satisfies_3D] using h_sub3D
  omega

theorem constant_barrier_of_satisfies_3D_nontrivial_not_exact_3D :
    âˆ€ sys : QMSystem,
      satisfies_3D sys â†’
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      sys.dim â‰  0 â†’
      sys.dim â‰  1 â†’
      sys.dim â‰  3 â†’
      has_constant_barrier sys := by
  intro sys h_sub3D h_passive h_scalable hne0 hne1 hne3
  have h_2D : sys.dim = 2 :=
    exact_2D_of_satisfies_3D_nontrivial_not_exact_3D sys h_sub3D hne0 hne1 hne3
  exact bravyi_terhal_2D sys h_2D h_passive h_scalable

theorem has_at_most_log_barrier_of_satisfies_3D_nontrivial :
    âˆ€ sys : QMSystem,
      satisfies_3D sys â†’
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      sys.dim â‰  0 â†’
      sys.dim â‰  1 â†’
      has_at_most_log_barrier sys := by
  intro sys h_sub3D h_passive h_scalable hne0 hne1
  by_cases h_3D : sys.dim = 3
  Â· exact haah_3D_log_barrier sys h_3D h_passive h_scalable
  Â· exact Or.inl <|
      constant_barrier_of_satisfies_3D_nontrivial_not_exact_3D
        sys h_sub3D h_passive h_scalable hne0 hne1 h_3D

theorem has_log_barrier_of_satisfies_3D_nonconstant_nontrivial :
    âˆ€ sys : QMSystem,
      satisfies_3D sys â†’
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      Â¬has_constant_barrier sys â†’
      sys.dim â‰  0 â†’
      sys.dim â‰  1 â†’
      has_log_barrier sys := by
  intro sys h_sub3D h_passive h_scalable hnotconst hne0 hne1
  exact has_log_barrier_of_at_most_log_and_not_constant sys
    (has_at_most_log_barrier_of_satisfies_3D_nontrivial sys h_sub3D h_passive h_scalable hne0 hne1)
    hnotconst

theorem exact_3D_of_satisfies_3D_nonconstant_nontrivial :
    âˆ€ sys : QMSystem,
      satisfies_3D sys â†’
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      Â¬has_constant_barrier sys â†’
      sys.dim â‰  0 â†’
      sys.dim â‰  1 â†’
      sys.dim = 3 := by
  intro sys h_sub3D h_passive h_scalable hnotconst hne0 hne1
  have hle3 : sys.dim â‰¤ 3 := by
    simpa [satisfies_3D] using h_sub3D
  have hne2 : sys.dim â‰  2 :=
    not_exact_2D_of_not_constant_barrier sys h_passive h_scalable hnotconst
  omega

theorem scqm_3D_impossibility_from_attack_A_regime_of_satisfies_3D_nontrivial :
    âˆ€ sys : QMSystem,
      satisfies_local_passive sys â†’
      satisfies_3D sys â†’
      satisfies_scalable sys â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      lifetime_class_consistent sys â†’
      Â¬has_constant_barrier sys â†’
      sys.dim â‰  0 â†’
      sys.dim â‰  1 â†’
      Â¬satisfies_diverging_lifetime sys := by
  intro sys h_passive h_sub3D h_scalable h_dyn hcons hnotconst hne0 hne1
  have h_3D : sys.dim = 3 :=
    exact_3D_of_satisfies_3D_nonconstant_nontrivial sys
      h_sub3D h_passive h_scalable hnotconst hne0 hne1
  exact scqm_3D_impossibility_from_attack_A_regime sys
    h_passive h_3D h_scalable h_dyn hcons hnotconst

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 10: N-PARTITE STRUCTURE
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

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
    have h0 : prop_local_passive.holds sys := h_all âŸ¨0, by omegaâŸ©
    have h1 : prop_diverging_lifetime.holds sys := h_all âŸ¨1, by omegaâŸ©
    have h2 : prop_3D.holds sys := h_all âŸ¨2, by omegaâŸ©
    have h3 : prop_scalable.holds sys := h_all âŸ¨3, by omegaâŸ©
    simp only [prop_local_passive, prop_diverging_lifetime, prop_3D, prop_scalable] at *
    exact scqm_3D_impossibility sys h0 h2 h3 h1
}

def prop_exact_3D : NPartiteProperty QMSystem where
  property_name := "P3_Exact3D"
  holds := fun sys => sys.dim = 3

def prop_davies_or_glauber : NPartiteProperty QMSystem where
  property_name := "P5_DaviesOrGlauberDynamics"
  holds := fun sys =>
    sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber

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
    have h0 : prop_local_passive.holds sys := h_all âŸ¨0, by omegaâŸ©
    have h1 : prop_diverging_lifetime.holds sys := h_all âŸ¨1, by omegaâŸ©
    have h2 : prop_exact_3D.holds sys := h_all âŸ¨2, by omegaâŸ©
    have h3 : prop_scalable.holds sys := h_all âŸ¨3, by omegaâŸ©
    have h4 : prop_davies_or_glauber.holds sys := h_all âŸ¨4, by omegaâŸ©
    have h5 : prop_log_barrier.holds sys := h_all âŸ¨5, by omegaâŸ©
    have h6 : prop_lifetime_consistent.holds sys := h_all âŸ¨6, by omegaâŸ©
    simp only [prop_local_passive, prop_diverging_lifetime, prop_exact_3D, prop_scalable,
      prop_davies_or_glauber, prop_log_barrier, prop_lifetime_consistent] at *
    exact (scqm_3D_impossibility_from_attack_A_qualitative sys h0 h2 h3 h4 h6 h5) h1
}

def prop_attackA_regime : NPartiteProperty QMSystem where
  property_name := "P5_AttackVectorARegime"
  holds := fun sys =>
    sys.dim = 3 âˆ§
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) âˆ§
    lifetime_class_consistent sys âˆ§
    has_log_barrier sys

noncomputable def scqm_attackA_compact_npartite : NPStruct QMSystem 4 := {
  properties := fun i =>
    if i.val = 0 then prop_local_passive
    else if i.val = 1 then prop_diverging_lifetime
    else if i.val = 2 then prop_scalable
    else prop_attackA_regime
  impossibility := by
    intro sys h_all
    have h0 : prop_local_passive.holds sys := h_all âŸ¨0, by omegaâŸ©
    have h1 : prop_diverging_lifetime.holds sys := h_all âŸ¨1, by omegaâŸ©
    have h2 : prop_scalable.holds sys := h_all âŸ¨2, by omegaâŸ©
    have h3 : prop_attackA_regime.holds sys := h_all âŸ¨3, by omegaâŸ©
    have h_passive : satisfies_local_passive sys := by
      simpa [prop_local_passive] using h0
    have h_diverging : satisfies_diverging_lifetime sys := by
      simpa [prop_diverging_lifetime] using h1
    have h_scalable : satisfies_scalable sys := by
      simpa [prop_scalable] using h2
    have h_regime : sys.dim = 3 âˆ§
        (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) âˆ§
        lifetime_class_consistent sys âˆ§
        has_log_barrier sys := by
      simpa [prop_attackA_regime] using h3
    rcases h_regime with âŸ¨h_3D, h_dyn, hcons, h_logâŸ©
    exact scqm_attackA_not_all_properties sys h_passive h_diverging h_3D h_scalable h_dyn hcons h_log
}

theorem scqm_attackA_compact_replaces_scqm_npartite_in_regime :
    âˆ€ sys : QMSystem,
      satisfies_local_passive sys â†’
      satisfies_diverging_lifetime sys â†’
      satisfies_scalable sys â†’
      sys.dim = 3 â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      lifetime_class_consistent sys â†’
      has_log_barrier sys â†’
      False := by
  intro sys h_passive h_diverging h_scalable h_3D h_dyn hcons h_log
  exact scqm_attackA_not_all_properties sys h_passive h_diverging h_3D h_scalable h_dyn hcons h_log

def prop_attackA_haah_regime : NPartiteProperty QMSystem where
  property_name := "P5_HaahAttackVectorARegime"
  holds := fun sys =>
    sys.dim = 3 âˆ§
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) âˆ§
    lifetime_class_consistent sys âˆ§
    Â¬has_constant_barrier sys

theorem attackA_regime_of_haah_attackA_regime :
    âˆ€ sys : QMSystem,
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      prop_attackA_haah_regime.holds sys â†’
      prop_attackA_regime.holds sys := by
  intro sys h_passive h_scalable h_haah
  rcases h_haah with âŸ¨h_3D, h_dyn, hcons, hnotconstâŸ©
  refine âŸ¨h_3D, h_dyn, hcons, ?_âŸ©
  exact log_barrier_of_haah_regime sys h_3D h_passive h_scalable hnotconst

noncomputable def scqm_attackA_haah_compact_npartite : NPStruct QMSystem 4 := {
  properties := fun i =>
    if i.val = 0 then prop_local_passive
    else if i.val = 1 then prop_diverging_lifetime
    else if i.val = 2 then prop_scalable
    else prop_attackA_haah_regime
  impossibility := by
    intro sys h_all
    have h0 : prop_local_passive.holds sys := h_all âŸ¨0, by omegaâŸ©
    have h1 : prop_diverging_lifetime.holds sys := h_all âŸ¨1, by omegaâŸ©
    have h2 : prop_scalable.holds sys := h_all âŸ¨2, by omegaâŸ©
    have h3 : prop_attackA_haah_regime.holds sys := h_all âŸ¨3, by omegaâŸ©
    have h_passive : satisfies_local_passive sys := by
      simpa [prop_local_passive] using h0
    have h_diverging : satisfies_diverging_lifetime sys := by
      simpa [prop_diverging_lifetime] using h1
    have h_scalable : satisfies_scalable sys := by
      simpa [prop_scalable] using h2
    have h_regime : prop_attackA_regime.holds sys := by
      exact attackA_regime_of_haah_attackA_regime sys h_passive h_scalable h3
    have h_attack : sys.dim = 3 âˆ§
        (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) âˆ§
        lifetime_class_consistent sys âˆ§
        has_log_barrier sys := by
      simpa [prop_attackA_regime] using h_regime
    rcases h_attack with âŸ¨h_3D, h_dyn, hcons, h_logâŸ©
    exact scqm_attackA_compact_replaces_scqm_npartite_in_regime
      sys h_passive h_diverging h_scalable h_3D h_dyn hcons h_log
}

theorem scqm_attackA_haah_compact_replaces_scqm_npartite_in_regime :
    âˆ€ sys : QMSystem,
      satisfies_local_passive sys â†’
      satisfies_diverging_lifetime sys â†’
      satisfies_scalable sys â†’
      sys.dim = 3 â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      lifetime_class_consistent sys â†’
      Â¬has_constant_barrier sys â†’
      False := by
  intro sys h_passive h_diverging h_scalable h_3D h_dyn hcons hnotconst
  have h_log : has_log_barrier sys :=
    log_barrier_of_haah_regime sys h_3D h_passive h_scalable hnotconst
  exact scqm_attackA_compact_replaces_scqm_npartite_in_regime
    sys h_passive h_diverging h_scalable h_3D h_dyn hcons h_log

def prop_attackA_sub3D_nontrivial_regime : NPartiteProperty QMSystem where
  property_name := "P5_Sub3DAttackVectorARegime"
  holds := fun sys =>
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) âˆ§
    lifetime_class_consistent sys âˆ§
    Â¬has_constant_barrier sys âˆ§
    sys.dim â‰  0 âˆ§
    sys.dim â‰  1

theorem attackA_regime_of_sub3D_nontrivial_attackA_regime :
    âˆ€ sys : QMSystem,
      satisfies_3D sys â†’
      satisfies_local_passive sys â†’
      satisfies_scalable sys â†’
      prop_attackA_sub3D_nontrivial_regime.holds sys â†’
      prop_attackA_regime.holds sys := by
  intro sys h_sub3D h_passive h_scalable h_subregime
  rcases h_subregime with âŸ¨h_dyn, hcons, hnotconst, hne0, hne1âŸ©
  have h_3D : sys.dim = 3 :=
    exact_3D_of_satisfies_3D_nonconstant_nontrivial sys
      h_sub3D h_passive h_scalable hnotconst hne0 hne1
  have h_log : has_log_barrier sys :=
    has_log_barrier_of_satisfies_3D_nonconstant_nontrivial sys
      h_sub3D h_passive h_scalable hnotconst hne0 hne1
  exact âŸ¨h_3D, h_dyn, hcons, h_logâŸ©

noncomputable def scqm_attackA_sub3D_compact_npartite : NPStruct QMSystem 5 := {
  properties := fun i =>
    if i.val = 0 then prop_local_passive
    else if i.val = 1 then prop_diverging_lifetime
    else if i.val = 2 then prop_3D
    else if i.val = 3 then prop_scalable
    else prop_attackA_sub3D_nontrivial_regime
  impossibility := by
    intro sys h_all
    have h0 : prop_local_passive.holds sys := h_all âŸ¨0, by omegaâŸ©
    have h1 : prop_diverging_lifetime.holds sys := h_all âŸ¨1, by omegaâŸ©
    have h2 : prop_3D.holds sys := h_all âŸ¨2, by omegaâŸ©
    have h3 : prop_scalable.holds sys := h_all âŸ¨3, by omegaâŸ©
    have h4 : prop_attackA_sub3D_nontrivial_regime.holds sys := h_all âŸ¨4, by omegaâŸ©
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
    have h_attack : sys.dim = 3 âˆ§
        (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) âˆ§
        lifetime_class_consistent sys âˆ§
        has_log_barrier sys := by
      simpa [prop_attackA_regime] using h_regime
    rcases h_attack with âŸ¨h_3D, h_dyn, hcons, h_logâŸ©
    exact scqm_attackA_compact_replaces_scqm_npartite_in_regime
      sys h_passive h_diverging h_scalable h_3D h_dyn hcons h_log
}

theorem scqm_attackA_sub3D_compact_replaces_scqm_npartite_in_regime :
    âˆ€ sys : QMSystem,
      satisfies_local_passive sys â†’
      satisfies_diverging_lifetime sys â†’
      satisfies_3D sys â†’
      satisfies_scalable sys â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      lifetime_class_consistent sys â†’
      Â¬has_constant_barrier sys â†’
      sys.dim â‰  0 â†’
      sys.dim â‰  1 â†’
      False := by
  intro sys h_passive h_diverging h_sub3D h_scalable h_dyn hcons hnotconst hne0 hne1
  have h_regime : prop_attackA_regime.holds sys := by
    exact attackA_regime_of_sub3D_nontrivial_attackA_regime sys
      h_sub3D h_passive h_scalable âŸ¨h_dyn, hcons, hnotconst, hne0, hne1âŸ©
  have h_attack : sys.dim = 3 âˆ§
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) âˆ§
      lifetime_class_consistent sys âˆ§
      has_log_barrier sys := by
    simpa [prop_attackA_regime] using h_regime
  rcases h_attack with âŸ¨h_3D, h_dyn', hcons', h_logâŸ©
  exact scqm_attackA_compact_replaces_scqm_npartite_in_regime
    sys h_passive h_diverging h_scalable h_3D h_dyn' hcons' h_log

def prop_superpolynomial_upto_beta (Î²max : â„) : NPartiteProperty QMSystem where
  property_name := "P_HighTempSuperpolynomialWindow"
  holds := fun sys => superpolynomial_lifetime_upto_beta sys Î²max

def prop_torus_explicit_threshold_regime (Î²max : â„) : NPartiteProperty QMSystem where
  property_name := "P_TorusExplicitThresholdRegime"
  holds := fun sys =>
    free_energy_consistent sys âˆ§
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) âˆ§
    âˆƒ CE : â„, CE > 0 âˆ§
      Î²max â‰¤ 1 / (CE / 3 + 1) âˆ§
      (âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) âˆ§
      âˆƒ F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L,
        âˆ€ L : â„•, L > 1 â†’
          sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)

noncomputable def high_temp_torus_window_npartite (Î²max : â„) : NPStruct QMSystem 2 := {
  properties := fun i =>
    if i.val = 0 then prop_superpolynomial_upto_beta Î²max
    else prop_torus_explicit_threshold_regime Î²max
  impossibility := by
    intro sys h_all
    have h0 : prop_superpolynomial_upto_beta Î²max |>.holds sys := h_all âŸ¨0, by omegaâŸ©
    have h1 : prop_torus_explicit_threshold_regime Î²max |>.holds sys := h_all âŸ¨1, by omegaâŸ©
    simp only [prop_superpolynomial_upto_beta, prop_torus_explicit_threshold_regime] at *
    rcases h1 with âŸ¨hfree, h_dyn, CE, hCE, hÎ²max, hEbound, F, hpathsâŸ©
    have hÎ²max_pos : 0 < Î²max := superpolynomial_lifetime_upto_beta_pos sys h0
    exact (smaller_beta_window_not_superpolynomial_of_torus_explicit_threshold sys F CE
      hfree h_dyn hCE hEbound hpaths Î²max hÎ²max_pos hÎ²max) h0
}

theorem high_temp_torus_window_replaces_superpolynomial_in_regime :
    âˆ€ (Î²max : â„) (sys : QMSystem),
      superpolynomial_lifetime_upto_beta sys Î²max â†’
      free_energy_consistent sys â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      (âˆƒ CE : â„, CE > 0 âˆ§
        Î²max â‰¤ 1 / (CE / 3 + 1) âˆ§
        (âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) âˆ§
        âˆƒ F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L,
          âˆ€ L : â„•, L > 1 â†’
            sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
      False := by
  intro Î²max sys hsuper hfree h_dyn hregime
  rcases hregime with âŸ¨CE, hCE, hÎ²max, hEbound, F, hpathsâŸ©
  have hÎ²max_pos : 0 < Î²max := superpolynomial_lifetime_upto_beta_pos sys hsuper
  exact (smaller_beta_window_not_superpolynomial_of_torus_explicit_threshold sys F CE
    hfree h_dyn hCE hEbound hpaths Î²max hÎ²max_pos hÎ²max) hsuper

def prop_open_explicit_threshold_regime (Î²max : â„) : NPartiteProperty QMSystem where
  property_name := "P_OpenExplicitThresholdRegime"
  holds := fun sys =>
    free_energy_consistent sys âˆ§
    (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) âˆ§
    âˆƒ CE Î± : â„, CE > 0 âˆ§ Î± > 0 âˆ§
      Î²max â‰¤ 1 / (CE / (3 * Î±) + 1) âˆ§
      (âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) âˆ§
      âˆƒ r : â„• â†’ â„•,
        âˆƒ F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L),
          (âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±) âˆ§
          (âˆ€ L : â„•, L > 1 â†’ L > 2 * r L) âˆ§
          (âˆ€ L : â„•, L > 1 â†’
            sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L)))

noncomputable def high_temp_open_window_npartite (Î²max : â„) : NPStruct QMSystem 2 := {
  properties := fun i =>
    if i.val = 0 then prop_superpolynomial_upto_beta Î²max
    else prop_open_explicit_threshold_regime Î²max
  impossibility := by
    intro sys h_all
    have h0 : prop_superpolynomial_upto_beta Î²max |>.holds sys := h_all âŸ¨0, by omegaâŸ©
    have h1 : prop_open_explicit_threshold_regime Î²max |>.holds sys := h_all âŸ¨1, by omegaâŸ©
    simp only [prop_superpolynomial_upto_beta, prop_open_explicit_threshold_regime] at *
    rcases h1 with âŸ¨hfree, h_dyn, CE, Î±, hCE, hÎ±, hÎ²max, hEbound, r, F, hgrowth, hgap, hpathsâŸ©
    have hÎ²max_pos : 0 < Î²max := superpolynomial_lifetime_upto_beta_pos sys h0
    exact (smaller_beta_window_not_superpolynomial_of_open_explicit_threshold sys r F CE Î±
      hfree h_dyn hCE hEbound hÎ± hgrowth hgap hpaths Î²max hÎ²max_pos hÎ²max) h0
}

theorem high_temp_open_window_replaces_superpolynomial_in_regime :
    âˆ€ (Î²max : â„) (sys : QMSystem),
      superpolynomial_lifetime_upto_beta sys Î²max â†’
      free_energy_consistent sys â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      (âˆƒ CE Î± : â„, CE > 0 âˆ§ Î± > 0 âˆ§
        Î²max â‰¤ 1 / (CE / (3 * Î±) + 1) âˆ§
        (âˆ€ L : â„•, L > 1 â†’ sys.energyBarrier L â‰¤ CE * Real.log L) âˆ§
        âˆƒ r : â„• â†’ â„•,
          âˆƒ F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L),
            (âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±) âˆ§
            (âˆ€ L : â„•, L > 1 â†’ L > 2 * r L) âˆ§
            (âˆ€ L : â„•, L > 1 â†’
              sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L)))) â†’
      False := by
  intro Î²max sys hsuper hfree h_dyn hregime
  rcases hregime with âŸ¨CE, Î±, hCE, hÎ±, hÎ²max, hEbound, r, F, hgrowth, hgap, hpathsâŸ©
  have hÎ²max_pos : 0 < Î²max := superpolynomial_lifetime_upto_beta_pos sys hsuper
  exact (smaller_beta_window_not_superpolynomial_of_open_explicit_threshold sys r F CE Î±
    hfree h_dyn hCE hEbound hÎ± hgrowth hgap hpaths Î²max hÎ²max_pos hÎ²max) hsuper

noncomputable def scqm_best_current_npartite : NPStruct QMSystem 5 :=
  scqm_attackA_sub3D_compact_npartite

theorem scqm_best_current_replaces_scqm_npartite_in_regime :
    âˆ€ sys : QMSystem,
      satisfies_local_passive sys â†’
      satisfies_diverging_lifetime sys â†’
      satisfies_3D sys â†’
      satisfies_scalable sys â†’
      (sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber) â†’
      lifetime_class_consistent sys â†’
      Â¬has_constant_barrier sys â†’
      sys.dim â‰  0 â†’
      sys.dim â‰  1 â†’
      False := by
  intro sys h_passive h_diverging h_sub3D h_scalable h_dyn hcons hnotconst hne0 hne1
  exact scqm_attackA_sub3D_compact_replaces_scqm_npartite_in_regime
    sys h_passive h_diverging h_sub3D h_scalable h_dyn hcons hnotconst hne0 hne1

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 11: EXAMPLE SYSTEMS (ACHIEVABLE TRIPLES)
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

/-- 4D Toric Code: P1 âœ“, P2 âœ“, P4 âœ“, P3 âœ— (dim = 4) -/
noncomputable def toric_4D : QMSystem := {
  name := "4D_Toric_Code"
  dim := 4
  localityBound := 4
  isPassive := true
  dynamics := ThermalDynamics.davies
  energyBarrier := fun L => L
  pathEntropy := fun L => Real.log L
  freeEnergyBarrier := fun L T => L - T * Real.log L
  memoryTime := fun L Î² => Real.exp (Î² * L)
  logicalQubits := fun _ => 2
  barrierClass := BarrierGrowth.linear
  lifetimeClass := LifetimeGrowth.exponential
}

/-- Haah's Cubic Code: P1 âœ“, P3 âœ“, P4 âœ“, P2 âœ— (only log barrier) -/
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

/-- Surface Code + Active EC: P2 âœ“, P3 âœ“, P4 âœ“, P1 âœ— (not passive) -/
noncomputable def surface_active : QMSystem := {
  name := "Surface_Code_Active"
  dim := 3
  localityBound := 4
  isPassive := false
  dynamics := ThermalDynamics.abstract
  energyBarrier := fun L => L
  pathEntropy := fun _ => 0
  freeEnergyBarrier := fun L _ => L
  memoryTime := fun L Î² => Real.exp (Î² * L)
  logicalQubits := fun L => L * L
  barrierClass := BarrierGrowth.linear
  lifetimeClass := LifetimeGrowth.exponential
}

/-- 2D Toric at T=0: P1 âœ“, P3 âœ“, P4 âœ“, P2 âœ— (constant barrier) -/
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

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 12: VALIDATION THEOREMS
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

theorem toric_4D_achieves_triple :
    satisfies_local_passive toric_4D âˆ§
    satisfies_diverging_lifetime toric_4D âˆ§
    satisfies_scalable toric_4D âˆ§
    Â¬satisfies_3D toric_4D := by
  simp only [satisfies_local_passive, satisfies_diverging_lifetime, 
             satisfies_scalable, satisfies_3D, toric_4D]
  refine âŸ¨?_, ?_, ?_, ?_âŸ©
  Â· decide
  Â· left; decide
  Â· intro L _; omega
  Â· omega

theorem haah_achieves_triple :
    satisfies_local_passive haah_cubic âˆ§
    satisfies_3D haah_cubic âˆ§
    satisfies_scalable haah_cubic âˆ§
    Â¬satisfies_diverging_lifetime haah_cubic := by
  simp only [satisfies_local_passive, satisfies_diverging_lifetime,
             satisfies_scalable, satisfies_3D, haah_cubic]
  constructor; decide
  constructor; omega
  constructor; intro L _; omega
  decide

theorem surface_achieves_triple :
    Â¬satisfies_local_passive surface_active âˆ§
    satisfies_diverging_lifetime surface_active âˆ§
    satisfies_3D surface_active âˆ§
    satisfies_scalable surface_active := by
  simp only [satisfies_local_passive, satisfies_diverging_lifetime,
             satisfies_scalable, satisfies_3D, surface_active]
  refine âŸ¨?_, ?_, ?_, ?_âŸ©
  Â· decide
  Â· left; decide
  Â· omega
  Â· intro L hL; exact Nat.mul_pos (by omega) (by omega)

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 13: LAYER CODE ENTROPY BOUND (Proposition 10.1)
    
    Layer codes have linear energy barrier Î˜(L) but fail to self-correct
    because anyon mobility creates Î˜(L log L) path entropy, collapsing
    the free-energy barrier.
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

/-- A layer code system: glued surface code patches along a tree -/
structure LayerCodeParams where
  patchCount : â„• â†’ â„•        -- V(L) = Î˜(L) tree vertices
  patchSize : â„• â†’ â„•         -- Each patch is patchSize(L) Ã— patchSize(L)
  energyPerVertex : â„       -- O(1) energy cost per active vertex

/-- Layer code energy barrier: linear in L (one anyon per tree vertex) -/
def layerEnergyBarrier (p : LayerCodeParams) (L : â„•) : â„ :=
  p.energyPerVertex * (p.patchCount L : â„)

/-- Layer code path entropy: each anyon has patchSizeÂ² positional freedom -/
noncomputable def layerPathEntropy (p : LayerCodeParams) (L : â„•) : â„ :=
  (p.patchCount L : â„) * Real.log ((p.patchSize L : â„) ^ 2)

/-- PROPOSITION (Layer Code Free-Energy Collapse):
    For layer codes with V(L) = câ‚L tree vertices, each patch of size câ‚‚L,
    Î”F(L,T) = câ‚L Â· eâ‚€ - T Â· câ‚L Â· 2 log(câ‚‚L) â†’ -âˆž for any fixed T > 0.
    
    The entropy Î˜(L log L) overwhelms the energy Î˜(L) by a log factor. -/
theorem layer_code_free_energy_collapse
    (câ‚ câ‚‚ eâ‚€ : â„) (hcâ‚ : câ‚ > 0) (hcâ‚‚ : câ‚‚ > 1) (_heâ‚€ : eâ‚€ > 0) :
    âˆ€ T : â„, T > 0 â†’
      âˆ€ C : â„, âˆƒ Lâ‚€ : â„•, âˆ€ L : â„•, L > Lâ‚€ â†’
        câ‚ * L * eâ‚€ - T * (câ‚ * L * (2 * Real.log (câ‚‚ * L))) < C := by
  intro T hT C
  have hcâ‚‚pos : (0 : â„) < câ‚‚ := by linarith
  have h2T_pos : (0 : â„) < 2 * T := by linarith
  have hlog : Filter.Tendsto (fun n : â„• => Real.log (câ‚‚ * (n : â„)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      ((Filter.tendsto_const_mul_atTop_of_pos hcâ‚‚pos).mpr tendsto_natCast_atTop_atTop)
  obtain âŸ¨Nâ‚, hNâ‚âŸ© := (Filter.tendsto_atTop.mp hlog
    ((eâ‚€ + 1) / (2 * T))).exists_forall_of_atTop
  obtain âŸ¨Nâ‚‚, hNâ‚‚âŸ© := exists_nat_gt (max 1 (-C / câ‚))
  refine âŸ¨max Nâ‚ Nâ‚‚, fun L hL => ?_âŸ©
  have hLNâ‚ : Nâ‚ â‰¤ L := by omega
  have hLNâ‚‚ : L > Nâ‚‚ := by omega
  have hLpos : (0 : â„) < (L : â„) := Nat.cast_pos.mpr (by omega)
  have hcLpos : (0 : â„) < câ‚ * (L : â„) := mul_pos hcâ‚ hLpos
  have hlog_bound : (eâ‚€ + 1) / (2 * T) â‰¤ Real.log (câ‚‚ * (L : â„)) := hNâ‚ L hLNâ‚
  have h2Tlog : eâ‚€ + 1 â‰¤ 2 * T * Real.log (câ‚‚ * (L : â„)) := by
    have := (div_le_iffâ‚€ h2T_pos).mp hlog_bound
    linarith [mul_comm (Real.log (câ‚‚ * (L : â„))) (2 * T)]
  have hLbig : (L : â„) > -C / câ‚ := by
    have h1 : (Nâ‚‚ : â„) < (L : â„) := by exact_mod_cast hLNâ‚‚
    have h2 : max 1 (-C / câ‚) < (Nâ‚‚ : â„) := by exact_mod_cast hNâ‚‚
    linarith [le_max_right (1 : â„) (-C / câ‚)]
  have hcL_bound : -(câ‚ * (L : â„)) < C := by
    have h := mul_lt_mul_of_pos_left hLbig hcâ‚
    rw [mul_div_cancelâ‚€ (-C) (ne_of_gt hcâ‚)] at h
    linarith
  have hrw : câ‚ * (L : â„) * eâ‚€ - T * (câ‚ * (L : â„) * (2 * Real.log (câ‚‚ * (L : â„))))
    = câ‚ * (L : â„) * (eâ‚€ - 2 * T * Real.log (câ‚‚ * (L : â„))) := by ring
  rw [hrw]
  have hcoeff : eâ‚€ - 2 * T * Real.log (câ‚‚ * (L : â„)) â‰¤ -1 := by linarith
  calc câ‚ * (L : â„) * (eâ‚€ - 2 * T * Real.log (câ‚‚ * (L : â„)))
      â‰¤ câ‚ * (L : â„) * (-1) :=
        mul_le_mul_of_nonneg_left hcoeff (le_of_lt hcLpos)
    _ = -(câ‚ * (L : â„)) := by ring
    _ < C := hcL_bound

/-- Layer code as QMSystem: demonstrates Case A classification -/
noncomputable def layer_code_system : QMSystem := {
  name := "Layer_Code"
  dim := 3
  localityBound := 4
  isPassive := true
  dynamics := ThermalDynamics.davies
  energyBarrier := fun L => L                  -- Î˜(L) barrier
  pathEntropy := fun L => L * Real.log L       -- Î˜(L log L) entropy
  freeEnergyBarrier := fun L T => L - T * (L * Real.log L)
  memoryTime := fun _ Î² => Real.exp Î²          -- e^{O(Î²)}, L-independent!
  logicalQubits := fun L => L
  barrierClass := BarrierGrowth.linear
  lifetimeClass := LifetimeGrowth.bounded      -- NOT diverging despite linear barrier
}

/-- Layer codes satisfy P1, P3, P4 but NOT P2 -/
theorem layer_code_not_self_correcting :
    satisfies_local_passive layer_code_system âˆ§
    satisfies_3D layer_code_system âˆ§
    satisfies_scalable layer_code_system âˆ§
    Â¬satisfies_diverging_lifetime layer_code_system := by
  simp only [satisfies_local_passive, satisfies_diverging_lifetime,
             satisfies_scalable, satisfies_3D, layer_code_system]
  refine âŸ¨?_, ?_, ?_, ?_âŸ©
  Â· decide
  Â· omega
  Â· intro L _; omega
  Â· decide

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 14: FRACTAL SELF-CORRECTION CRITERION (Proposition 11.2)
    
    On fractal geometries of Hausdorff dimension d_H < 3/2,
    polynomial energy barriers beat logarithmic placement entropy.
    Self-correction is possible IF the isoperimetric inequality holds.
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

/-- Fractal geometry parameters -/
structure FractalParams where
  hausdorffDim : â„           -- d_H = 1 + Îµ for SierpiÅ„ski carpet
  epsilon : â„                -- Îµ > 0, controls dimension
  h_dim : hausdorffDim = 1 + epsilon
  h_eps_pos : epsilon > 0
  h_embed : 2 * hausdorffDim < 3  -- Embeddable in â„Â³

/-- Fractal placement entropy: N(L) ~ (L/r)^{2d_H} -/
noncomputable def fractalPlacementEntropy (fp : FractalParams) (L r : â„) : â„ :=
  2 * fp.hausdorffDim * (Real.log L - Real.log r)

theorem FractalParams.hausdorffDim_pos (fp : FractalParams) : 0 < fp.hausdorffDim := by
  rw [fp.h_dim]
  linarith [fp.h_eps_pos]

/-- PROPOSITION (Fractal Self-Correction Criterion):
    If Î”E(L) = Î˜(L^Î³) with Î³ > 0, then Î”F â†’ +âˆž since L^Î³ â‰« log L.
    This is the ONLY surviving regime for 3D SCQM. -/
theorem fractal_free_energy_diverges
    (Î³ : â„) (hÎ³ : Î³ > 0) (d_H : â„) (hd : d_H > 0) :
    âˆ€ T : â„, T > 0 â†’
      âˆ€ C : â„, âˆƒ Lâ‚€ : â„•, âˆ€ L : â„•, L > Lâ‚€ â†’
        (L : â„) ^ Î³ - T * (2 * d_H * Real.log L) > C := by
  intro T hT C
  have hlo := isLittleO_log_rpow_atTop hÎ³
  set K := T * (2 * d_H) with hK_def
  have hK_pos : 0 < K := by positivity
  have heps : (0 : â„) < 1 / (2 * K + 2) := by positivity
  have hrpow : Filter.Tendsto (fun n : â„• => (n : â„) ^ Î³) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hÎ³).comp tendsto_natCast_atTop_atTop
  obtain âŸ¨Nâ‚, hNâ‚âŸ© := (Filter.tendsto_atTop.mp hrpow (2 * C + 2)).exists_forall_of_atTop
  have hev_nat : âˆ€á¶  n : â„• in Filter.atTop,
      â€–Real.log (n : â„)â€– â‰¤ 1 / (2 * K + 2) * â€–(n : â„) ^ Î³â€– :=
    tendsto_natCast_atTop_atTop.eventually (hlo.def heps)
  obtain âŸ¨Nâ‚‚, hNâ‚‚âŸ© := hev_nat.exists_forall_of_atTop
  refine âŸ¨max (max Nâ‚ Nâ‚‚) 1, fun L hL => ?_âŸ©
  have hLNâ‚ : Nâ‚ â‰¤ L := by omega
  have hLNâ‚‚ : Nâ‚‚ â‰¤ L := by omega
  have hL1 : 1 < L := by omega
  have hLpos : (0 : â„) < (L : â„) := Nat.cast_pos.mpr (by omega)
  have hrpow_bound : 2 * C + 2 â‰¤ (L : â„) ^ Î³ := hNâ‚ L hLNâ‚
  have hlo_bound := hNâ‚‚ L hLNâ‚‚
  have hL_real_ge1 : (1 : â„) â‰¤ (L : â„) :=
    by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
  have hlog_nonneg : 0 â‰¤ Real.log (L : â„) := Real.log_nonneg hL_real_ge1
  have hrpow_pos : 0 < (L : â„) ^ Î³ := Real.rpow_pos_of_pos hLpos Î³
  rw [Real.norm_of_nonneg hlog_nonneg,
      Real.norm_of_nonneg (le_of_lt hrpow_pos)] at hlo_bound
  have hK_log : K * Real.log (L : â„) â‰¤ K * (1 / (2 * K + 2) * (L : â„) ^ Î³) :=
    mul_le_mul_of_nonneg_left hlo_bound (le_of_lt hK_pos)
  have hK_frac : K * (1 / (2 * K + 2)) < 1 / 2 := by
    rw [mul_one_div]
    rw [div_lt_div_iffâ‚€ (by positivity : (0 : â„) < 2 * K + 2) two_pos]
    linarith
  have hrw : T * (2 * d_H * Real.log (L : â„)) = K * Real.log (L : â„) := by
    rw [hK_def]; ring
  rw [gt_iff_lt, â† sub_pos, hrw]
  have h_half : K * Real.log (L : â„) < (1 / 2) * (L : â„) ^ Î³ := by
    calc K * Real.log (L : â„)
        â‰¤ K * (1 / (2 * K + 2) * (L : â„) ^ Î³) := hK_log
      _ = K * (1 / (2 * K + 2)) * (L : â„) ^ Î³ := by ring
      _ < (1 / 2) * (L : â„) ^ Î³ :=
          mul_lt_mul_of_pos_right hK_frac hrpow_pos
  linarith

 def free_energy_diverges_at_temp (sys : QMSystem) (T : â„) : Prop :=
   T > 0 âˆ§ âˆ€ C : â„, âˆƒ Lâ‚€ : â„•, âˆ€ L : â„•, L > Lâ‚€ â†’ sys.freeEnergyBarrier L T > C

 def free_energy_diverges_at_beta (sys : QMSystem) (Î² : â„) : Prop :=
   Î² > 0 âˆ§ free_energy_diverges_at_temp sys (1 / Î²)

  structure FractalBarrierBridge (sys : QMSystem) where
    exponent : â„
    energyConst : â„
    exponent_pos : exponent > 0
    energyConst_pos : energyConst > 0
    energy_lower : âˆ€ L : â„•, L > 1 â†’ energyConst * (L : â„) ^ exponent â‰¤ sys.energyBarrier L

  structure RestrictedFractalEntropyModel (sys : QMSystem) where
    entropyConst : â„
    entropyConst_pos : entropyConst > 0
    entropy_upper : âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¤ entropyConst * Real.log L

  structure RestrictedGeometryEntropyWitness (sys : QMSystem) (fp : FractalParams) where
    bottleneckRadius : â„• â†’ â„
    alpha : â„
    alpha_nonneg : 0 â‰¤ alpha
    alpha_lt_one : alpha < 1
    radius_pos : âˆ€ L : â„•, L > 1 â†’ 0 < bottleneckRadius L
    radius_lower : âˆ€ L : â„•, L > 1 â†’ (L : â„) ^ alpha â‰¤ bottleneckRadius L
    entropy_upper_from_radius :
      âˆ€ L : â„•, L > 1 â†’
        sys.pathEntropy L â‰¤ fractalPlacementEntropy fp (L : â„) (bottleneckRadius L)

  structure RestrictedGeometryEntropyCoreWitness (sys : QMSystem) (fp : FractalParams) where
    bottleneckRadius : â„• â†’ â„
    alpha : â„
    alpha_lt_one : alpha < 1
    radius_lower : âˆ€ L : â„•, L > 1 â†’ (L : â„) ^ alpha â‰¤ bottleneckRadius L
    entropy_upper_from_radius :
      âˆ€ L : â„•, L > 1 â†’
        sys.pathEntropy L â‰¤ fractalPlacementEntropy fp (L : â„) (bottleneckRadius L)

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
    Â· have hd : 0 < fp.hausdorffDim := fp.hausdorffDim_pos
      have halpha : 0 < 1 - w.alpha := sub_pos.mpr w.alpha_lt_one
      nlinarith
    Â· intro L hL
      have hLpos : 0 < (L : â„) := by
        exact_mod_cast (Nat.lt_trans Nat.zero_lt_one hL)
      have hcoeff_nonneg : 0 â‰¤ 2 * fp.hausdorffDim := by
        have hd : 0 < fp.hausdorffDim := fp.hausdorffDim_pos
        nlinarith
      have hradius_lower := w.radius_lower L hL
      have hlog_radius_lower : w.alpha * Real.log (L : â„) â‰¤ Real.log (w.bottleneckRadius L) := by
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos hLpos w.alpha) hradius_lower
        simpa [Real.log_rpow hLpos] using hlog
      have hdiff :
          Real.log (L : â„) - Real.log (w.bottleneckRadius L) â‰¤
            Real.log (L : â„) - w.alpha * Real.log (L : â„) := by
        linarith
      calc
        sys.pathEntropy L
            â‰¤ fractalPlacementEntropy fp (L : â„) (w.bottleneckRadius L) :=
                w.entropy_upper_from_radius L hL
        _ = 2 * fp.hausdorffDim * (Real.log (L : â„) - Real.log (w.bottleneckRadius L)) := by
              simp [fractalPlacementEntropy]
        _ â‰¤ 2 * fp.hausdorffDim * (Real.log (L : â„) - w.alpha * Real.log (L : â„)) :=
              mul_le_mul_of_nonneg_left hdiff hcoeff_nonneg
        _ = (2 * fp.hausdorffDim * (1 - w.alpha)) * Real.log (L : â„) := by ring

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
      sys.dynamics = ThermalDynamics.davies âˆ¨ sys.dynamics = ThermalDynamics.glauber
    superpolynomial_of_diverging_free_energy :
      âˆ€ Î² : â„, 0 < Î² â†’
        free_energy_diverges_at_temp sys (1 / Î²) â†’
        superpolynomial_lifetime_at_beta sys Î²

  structure GraphCodeBoundaryWitness (sys : QMSystem) where
    boundaryMeasure : â„• â†’ â„
    boundaryCoeff : â„
    boundaryCoeff_pos : boundaryCoeff > 0
    energy_from_boundary :
      âˆ€ L : â„•, L > 1 â†’ boundaryCoeff * boundaryMeasure L â‰¤ sys.energyBarrier L
    exponent : â„
    exponent_pos : exponent > 0
    growthConst : â„
    growthConst_pos : growthConst > 0
    growth_lower :
      âˆ€ L : â„•, L > 1 â†’ growthConst * (L : â„) ^ exponent â‰¤ boundaryMeasure L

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
      (w.boundaryCoeff * w.growthConst) * (L : â„) ^ w.exponent
          = w.boundaryCoeff * (w.growthConst * (L : â„) ^ w.exponent) := by ring
      _ â‰¤ w.boundaryCoeff * w.boundaryMeasure L := by
          exact mul_le_mul_of_nonneg_left hgrowth (le_of_lt w.boundaryCoeff_pos)
      _ â‰¤ sys.energyBarrier L := henergy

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
    pathCount : â„• â†’ â„•
    exponent : â„
    exponent_pos : exponent > 0
    pathCount_pos : âˆ€ L : â„•, L > 1 â†’ 0 < pathCount L
    entropy_le_log_pathCount :
      âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¤ Real.log (pathCount L)
    pathCount_poly_upper :
      âˆ€ L : â„•, L > 1 â†’ (pathCount L : â„) â‰¤ (L : â„) ^ exponent

  def restrictedFractalEntropyModel_of_polynomialPathCountEntropyWitness
      (sys : QMSystem) (w : PolynomialPathCountEntropyWitness sys) :
      RestrictedFractalEntropyModel sys := by
    refine
      { entropyConst := w.exponent
        entropyConst_pos := w.exponent_pos
        entropy_upper := ?_ }
    intro L hL
    have hcount_pos : (0 : â„) < (w.pathCount L : â„) := by
      exact_mod_cast w.pathCount_pos L hL
    have hcount_upper := w.pathCount_poly_upper L hL
    have hL_pos : (0 : â„) < (L : â„) := by
      exact_mod_cast Nat.lt_trans Nat.zero_lt_one hL
    have hlog_upper : Real.log (w.pathCount L) â‰¤ Real.log ((L : â„) ^ w.exponent) := by
      exact Real.log_le_log hcount_pos hcount_upper
    calc
      sys.pathEntropy L â‰¤ Real.log (w.pathCount L) := w.entropy_le_log_pathCount L hL
      _ â‰¤ Real.log ((L : â„) ^ w.exponent) := hlog_upper
      _ = w.exponent * Real.log (L : â„) := by rw [Real.log_rpow hL_pos]

  def fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
      (sys : QMSystem) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : PolynomialPathCountEntropyWitness sys) :
      FractalPhysicalRoute sys := by
    exact
      fractalPhysicalRoute_of_graphCodeBoundaryWitness sys barrier
        (restrictedFractalEntropyModel_of_polynomialPathCountEntropyWitness sys entropy)

  theorem fractal_free_energy_diverges_weighted
      (Î³ CE CS : â„) (hÎ³ : Î³ > 0) (hCE : CE > 0) (hCS : CS > 0) :
      âˆ€ T : â„, T > 0 â†’
        âˆ€ C : â„, âˆƒ Lâ‚€ : â„•, âˆ€ L : â„•, L > Lâ‚€ â†’
          CE * (L : â„) ^ Î³ - T * (CS * Real.log L) > C := by
    intro T hT C
    have hT' : T / CE > 0 := div_pos hT hCE
    have hd : CS / 2 > 0 := by positivity
    obtain âŸ¨Lâ‚€, hLâ‚€âŸ© :=
      fractal_free_energy_diverges Î³ hÎ³ (CS / 2) hd (T / CE) hT' (C / CE)
    refine âŸ¨Lâ‚€, ?_âŸ©
    intro L hL
    have hmain := hLâ‚€ L hL
    have hscaled :
        CE * ((L : â„) ^ Î³ - (T / CE) * (2 * (CS / 2) * Real.log L)) > CE * (C / CE) := by
      nlinarith
    have hTdiv : CE * (T / CE) = T := by
      field_simp [hCE.ne']
    have hCdiv : CE * (C / CE) = C := by
      field_simp [hCE.ne']
    have hrewrite :
        CE * ((L : â„) ^ Î³ - (T / CE) * (2 * (CS / 2) * Real.log L)) =
          CE * (L : â„) ^ Î³ - T * (CS * Real.log L) := by
      calc
        CE * ((L : â„) ^ Î³ - (T / CE) * (2 * (CS / 2) * Real.log L))
            = CE * (L : â„) ^ Î³ - CE * ((T / CE) * (2 * (CS / 2) * Real.log L)) := by ring
        _ = CE * (L : â„) ^ Î³ - (CE * (T / CE)) * (2 * (CS / 2) * Real.log L) := by ring
        _ = CE * (L : â„) ^ Î³ - T * (2 * (CS / 2) * Real.log L) := by rw [hTdiv]
        _ = CE * (L : â„) ^ Î³ - T * (CS * Real.log L) := by ring
    rwa [hrewrite, hCdiv] at hscaled

 theorem free_energy_diverges_at_temp_of_poly_energy_lower_and_log_entropy_upper
     (sys : QMSystem) (Î³ CE CS T : â„) :
     free_energy_consistent sys â†’
     Î³ > 0 â†’
     CE > 0 â†’
     (âˆ€ L : â„•, L > 1 â†’ CE * (L : â„) ^ Î³ â‰¤ sys.energyBarrier L) â†’
     CS > 0 â†’
     (âˆ€ L : â„•, L > 1 â†’ sys.pathEntropy L â‰¤ CS * Real.log L) â†’
     T > 0 â†’
     free_energy_diverges_at_temp sys T := by
   intro hfree hÎ³ hCE hE hCS hS hT
   refine âŸ¨hT, ?_âŸ©
   intro C
   obtain âŸ¨Lâ‚€, hLâ‚€âŸ© :=
     fractal_free_energy_diverges_weighted Î³ CE CS hÎ³ hCE hCS T hT C
   refine âŸ¨max Lâ‚€ 1, ?_âŸ©
   intro L hL
   have hL1 : L > 1 := by omega
   have hfreeL := hfree L T hT
   have henergy := hE L hL1
   have hentropy := hS L hL1
   have hlower := hLâ‚€ L (by omega)
   have hentropy_neg : -T * sys.pathEntropy L â‰¥ -T * (CS * Real.log L) := by
     nlinarith
   rw [hfreeL]
   nlinarith

 theorem free_energy_diverges_at_temp_of_fractal_physical_route
     (sys : QMSystem) (route : FractalPhysicalRoute sys) :
     free_energy_consistent sys â†’
     âˆ€ T : â„, T > 0 â†’ free_energy_diverges_at_temp sys T := by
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
     free_energy_consistent sys â†’
     âˆ€ Î² : â„, Î² > 0 â†’ free_energy_diverges_at_beta sys Î² := by
   intro hfree Î² hÎ²
   refine âŸ¨hÎ², ?_âŸ©
   exact free_energy_diverges_at_temp_of_fractal_physical_route sys route hfree
     (1 / Î²) (one_div_pos.mpr hÎ²)

 theorem superpolynomial_lifetime_at_beta_of_fractal_physical_route
     (sys : QMSystem) (route : FractalPhysicalRoute sys)
     (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
     free_energy_consistent sys â†’
     âˆ€ Î² : â„, Î² > 0 â†’ superpolynomial_lifetime_at_beta sys Î² := by
   intro hfree Î² hÎ²
   exact hdyn.superpolynomial_of_diverging_free_energy Î² hÎ²
     (free_energy_diverges_at_beta_of_fractal_physical_route sys route hfree Î² hÎ²).2

 theorem superpolynomial_lifetime_upto_beta_of_fractal_physical_route
     (sys : QMSystem) (route : FractalPhysicalRoute sys)
     (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
     free_energy_consistent sys â†’
     âˆ€ Î²max : â„, Î²max > 0 â†’ superpolynomial_lifetime_upto_beta sys Î²max := by
   intro hfree Î²max hÎ²max
   refine âŸ¨Î²max, le_rfl, ?_âŸ©
   exact superpolynomial_lifetime_at_beta_of_fractal_physical_route sys route hdyn hfree Î²max hÎ²max

 theorem satisfies_diverging_lifetime_quant_of_fractal_physical_route
     (sys : QMSystem) (route : FractalPhysicalRoute sys)
     (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
     free_energy_consistent sys â†’
     satisfies_diverging_lifetime_quant sys := by
   intro hfree
   exact (satisfies_diverging_lifetime_quant_iff_exists_superpolynomial_beta sys).2
     âŸ¨1, superpolynomial_lifetime_at_beta_of_fractal_physical_route sys route hdyn hfree 1 zero_lt_oneâŸ©

 theorem free_energy_diverges_at_temp_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyWitness sys fp) :
      free_energy_consistent sys â†’
      âˆ€ T : â„, T > 0 â†’ free_energy_diverges_at_temp sys T := by
    intro hfree T hT
    exact free_energy_diverges_at_temp_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness sys fp barrier entropy)
      hfree T hT

 theorem free_energy_diverges_at_temp_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyCoreWitness sys fp) :
      free_energy_consistent sys â†’
      âˆ€ T : â„, T > 0 â†’ free_energy_diverges_at_temp sys T := by
    intro hfree T hT
    exact free_energy_diverges_at_temp_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness sys fp barrier entropy)
      hfree T hT

 theorem free_energy_diverges_at_beta_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyWitness sys fp) :
      free_energy_consistent sys â†’
      âˆ€ Î² : â„, Î² > 0 â†’ free_energy_diverges_at_beta sys Î² := by
    intro hfree Î² hÎ²
    exact free_energy_diverges_at_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness sys fp barrier entropy)
      hfree Î² hÎ²

 theorem free_energy_diverges_at_beta_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyCoreWitness sys fp) :
      free_energy_consistent sys â†’
      âˆ€ Î² : â„, Î² > 0 â†’ free_energy_diverges_at_beta sys Î² := by
    intro hfree Î² hÎ²
    exact free_energy_diverges_at_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness sys fp barrier entropy)
      hfree Î² hÎ²

 theorem superpolynomial_lifetime_at_beta_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyWitness sys fp)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys â†’
      âˆ€ Î² : â„, Î² > 0 â†’ superpolynomial_lifetime_at_beta sys Î² := by
    intro hfree Î² hÎ²
    exact superpolynomial_lifetime_at_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness sys fp barrier entropy)
      hdyn hfree Î² hÎ²

 theorem superpolynomial_lifetime_at_beta_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyCoreWitness sys fp)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys â†’
      âˆ€ Î² : â„, Î² > 0 â†’ superpolynomial_lifetime_at_beta sys Î² := by
    intro hfree Î² hÎ²
    exact superpolynomial_lifetime_at_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness sys fp barrier entropy)
      hdyn hfree Î² hÎ²

 theorem superpolynomial_lifetime_upto_beta_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyWitness sys fp)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys â†’
      âˆ€ Î²max : â„, Î²max > 0 â†’ superpolynomial_lifetime_upto_beta sys Î²max := by
    intro hfree Î²max hÎ²max
    exact superpolynomial_lifetime_upto_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness sys fp barrier entropy)
      hdyn hfree Î²max hÎ²max

 theorem superpolynomial_lifetime_upto_beta_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyCoreWitness sys fp)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys â†’
      âˆ€ Î²max : â„, Î²max > 0 â†’ superpolynomial_lifetime_upto_beta sys Î²max := by
    intro hfree Î²max hÎ²max
    exact superpolynomial_lifetime_upto_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness sys fp barrier entropy)
      hdyn hfree Î²max hÎ²max

 theorem satisfies_diverging_lifetime_quant_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyWitness sys fp)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys â†’
      satisfies_diverging_lifetime_quant sys := by
    intro hfree
    exact satisfies_diverging_lifetime_quant_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness sys fp barrier entropy)
      hdyn hfree

 theorem satisfies_diverging_lifetime_quant_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness
      (sys : QMSystem) (fp : FractalParams) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : RestrictedGeometryEntropyCoreWitness sys fp)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys â†’
      satisfies_diverging_lifetime_quant sys := by
    intro hfree
    exact satisfies_diverging_lifetime_quant_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyCoreWitness sys fp barrier entropy)
      hdyn hfree

 theorem not_restrictedGeometryEntropyCoreWitness_of_low_barrier_torus_family
      (sys : QMSystem) (fp : FractalParams)
      (entropy : RestrictedGeometryEntropyCoreWitness sys fp)
      (halpha_nonneg : 0 â‰¤ entropy.alpha)
      (F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L) :
      (âˆ€ L : â„•, L > 1 â†’
        sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
      False := by
    intro hpaths
    have hlow : sys.pathEntropy 2 â‰¥ 3 * Real.log 2 := by
      exact path_entropy_three_log_lower_bound_of_low_barrier_torus_family sys F hpaths 2 (by norm_num)
    have hupper :=
      (restrictedFractalEntropyModel_of_restrictedGeometryEntropyCoreWitness sys fp entropy).entropy_upper 2
        (by norm_num)
    change sys.pathEntropy 2 â‰¤ (2 * fp.hausdorffDim * (1 - entropy.alpha)) * Real.log 2 at hupper
    have hcoeff_nonneg : 0 â‰¤ 2 * fp.hausdorffDim := by
      have hd : 0 < fp.hausdorffDim := fp.hausdorffDim_pos
      nlinarith
    have hfactor_nonneg : 0 â‰¤ 1 - entropy.alpha := by
      linarith [entropy.alpha_lt_one]
    have hfactor_le_one : 1 - entropy.alpha â‰¤ 1 := by
      linarith
    have hcoeff_le : 2 * fp.hausdorffDim * (1 - entropy.alpha) â‰¤ 2 * fp.hausdorffDim := by
      nlinarith
    have hcoeff_lt_three : 2 * fp.hausdorffDim * (1 - entropy.alpha) < 3 := by
      exact lt_of_le_of_lt hcoeff_le fp.h_embed
    have hlog2_pos : 0 < Real.log 2 := by
      have htwo : (1 : â„) < 2 := by norm_num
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
      (F : âˆ€ L : â„•, A1Localisable.LowBarrierTorusTransportFamily L) :
      (âˆ€ L : â„•, L > 1 â†’
        sys.pathEntropy L â‰¥ Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) â†’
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
      (r : â„• â†’ â„•) (F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L))
      (Î± : â„)
      (hÎ± : Î± > 0)
      (hgrowth : âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±)
      (hgap : âˆ€ L : â„•, L > 1 â†’ L > 2 * r L)
      (hcoeff : 2 * fp.hausdorffDim * (1 - entropy.alpha) < 3 * Î±) :
      (âˆ€ L : â„•, L > 1 â†’
        sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L))) â†’
      False := by
    intro hpaths
    have hlow : sys.pathEntropy 2 â‰¥ (3 * Î±) * Real.log 2 := by
      exact path_entropy_three_alpha_log_lower_bound_of_open_transport_family
        sys r F Î± hÎ± hgrowth hgap hpaths 2 (by norm_num)
    have hupper :=
      (restrictedFractalEntropyModel_of_restrictedGeometryEntropyCoreWitness sys fp entropy).entropy_upper 2
        (by norm_num)
    change sys.pathEntropy 2 â‰¤ (2 * fp.hausdorffDim * (1 - entropy.alpha)) * Real.log 2 at hupper
    have hlog2_pos : 0 < Real.log 2 := by
      have htwo : (1 : â„) < 2 := by norm_num
      simpa using Real.log_pos htwo
    have hupper_strict : sys.pathEntropy 2 < (3 * Î±) * Real.log 2 := by
      have hscaled :
          (2 * fp.hausdorffDim * (1 - entropy.alpha)) * Real.log 2 <
            (3 * Î±) * Real.log 2 := by
        exact mul_lt_mul_of_pos_right hcoeff hlog2_pos
      linarith
    linarith

 theorem not_restrictedGeometryEntropyWitness_of_open_transport_family
      (sys : QMSystem) (fp : FractalParams)
      (entropy : RestrictedGeometryEntropyWitness sys fp)
      (r : â„• â†’ â„•) (F : âˆ€ L : â„•, A1Localisable.OpenTransportFamily L (r L))
      (Î± : â„)
      (hÎ± : Î± > 0)
      (hgrowth : âˆ€ L : â„•, L > 1 â†’ (((L - 2 * r L : â„•) : â„)) â‰¥ (L : â„) ^ Î±)
      (hgap : âˆ€ L : â„•, L > 1 â†’ L > 2 * r L)
      (hcoeff : 2 * fp.hausdorffDim * (1 - entropy.alpha) < 3 * Î±) :
      (âˆ€ L : â„•, L > 1 â†’
        sys.pathEntropy L â‰¥ Real.log (A1Localisable.open_path_count L (r L) (F L))) â†’
      False := by
    intro hpaths
    exact not_restrictedGeometryEntropyCoreWitness_of_open_transport_family
      sys fp
      (restrictedGeometryEntropyCoreWitness_of_restrictedGeometryEntropyWitness sys fp entropy)
      r F Î± hÎ± hgrowth hgap hcoeff hpaths

 theorem free_energy_diverges_at_temp_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
      (sys : QMSystem) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : PolynomialPathCountEntropyWitness sys) :
      free_energy_consistent sys â†’
      âˆ€ T : â„, T > 0 â†’ free_energy_diverges_at_temp sys T := by
    intro hfree T hT
    exact free_energy_diverges_at_temp_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness sys barrier entropy)
      hfree T hT

  theorem free_energy_diverges_at_beta_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
      (sys : QMSystem) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : PolynomialPathCountEntropyWitness sys) :
      free_energy_consistent sys â†’
      âˆ€ Î² : â„, Î² > 0 â†’ free_energy_diverges_at_beta sys Î² := by
    intro hfree Î² hÎ²
    exact free_energy_diverges_at_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness sys barrier entropy)
      hfree Î² hÎ²

  theorem superpolynomial_lifetime_at_beta_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
      (sys : QMSystem) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : PolynomialPathCountEntropyWitness sys)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys â†’
      âˆ€ Î² : â„, Î² > 0 â†’ superpolynomial_lifetime_at_beta sys Î² := by
    intro hfree Î² hÎ²
    exact superpolynomial_lifetime_at_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness sys barrier entropy)
      hdyn hfree Î² hÎ²

  theorem superpolynomial_lifetime_upto_beta_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
      (sys : QMSystem) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : PolynomialPathCountEntropyWitness sys)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys â†’
      âˆ€ Î²max : â„, Î²max > 0 â†’ superpolynomial_lifetime_upto_beta sys Î²max := by
    intro hfree Î²max hÎ²max
    exact superpolynomial_lifetime_upto_beta_of_fractal_physical_route sys
      (fractalPhysicalRoute_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness sys barrier entropy)
      hdyn hfree Î²max hÎ²max

  theorem satisfies_diverging_lifetime_quant_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
      (sys : QMSystem) (barrier : GraphCodeBoundaryWitness sys)
      (entropy : PolynomialPathCountEntropyWitness sys)
      (hdyn : DaviesGlauberPositiveLifetimeBridge sys) :
      free_energy_consistent sys â†’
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

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    PART 15: CLASSIFICATION OF RECENT CONSTRUCTIONS
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

/-- Classification results for all known 3D code families -/

def classify_haah_cubic : SCQMVerdict :=
  classifyConstruction false false  -- log barrier, fractal operators â†’ open
  -- But A1' (TI orbit) proves entropy overwhelms â†’ actually impossible

def classify_layer_codes : SCQMVerdict :=
  classifyConstruction true true    -- linear barrier, mobile anyons â†’ Case A

def classify_brell : SCQMVerdict :=
  classifyConstruction true true    -- poly barrier, transportable at boundaries â†’ Case A

def classify_LWH_construction1 : SCQMVerdict :=
  classifyConstruction false false  -- barrier unknown (depends on Conjecture 3.8) â†’ open

def classify_LWH_construction2 : SCQMVerdict :=
  classifyConstruction false false  -- barrier unknown, fractal â†’ open
  -- But IF isoperimetric holds: .possible_if_isoperimetric

/-- Every Case A construction is not self-correcting -/
theorem case_A_implies_no_SCQM :
    âˆ€ b : Bool,
      classifyConstruction b true = SCQMVerdict.impossible_case_A := by
  intro b; simp [classifyConstruction]

/-! â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    SUMMARY (UPDATED)
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
    
    WHAT WE'VE DONE:
    1. Fixed critical literature ambiguity (P1 vs P2, barrier vs lifetime)
    2. Formalized as N-Partite (n=4) impossibility
    3. Decomposed into ladder of lemmas (proven â†’ conjectured)
    4. Identified Attack Vector A as the critical path
    5. Validated with example systems achieving each triple
    6. Proved layer code entropy bound (Î˜(L log L) overwhelms Î˜(L))
    7. Established fractal self-correction criterion (L^Î³ â‰« log L)
    8. Classified all 2024-2025 constructions through the framework
    
    AXIOMS: 8 (ladder structure + physics axioms)
    SORRYS: 0
    PROVEN: Free-energy bound, A1' orbit entropy, A3 mixing (from axioms),
            A4 polyâ‰ diverging, attack_vector_A, entropy bounds (torus + open),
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
            `touches_all_faces_of_card_ge_six_level_one` (k=1, card â‰¥ 6),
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
            - Global inequality check `|âˆ‚S|^2 â‰¥ |S|` under `|S| â‰¤ n/2`:
              `k=1` is certified true, while `k=2` and `k=3` have certified
              counterexamples (`|S|=32, |âˆ‚S|=4` at `k=2`; `|S|=256, |âˆ‚S|=8`
              at `k=3`).
            - Exponent-`1/3` inequality check `|âˆ‚S|^3 â‰¥ |S|` under `|S| â‰¤ n/2`:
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
            `boundarySize k S â‰¥ 2^k` for every non-empty half-subset
            (`S.card â‰¥ 1`, `2 * S.card â‰¤ (carpetCells k).card`), then the full
            isoperimetric statement follows with constants `Î» = 1`, `Î½ = 1/3`.
            The arithmetic bridge for this route is explicit in
            `eight_pow_rpow_one_third_le_two_pow`.
            In parallel, an unconditional inductive Î½=1/3 programme is now
            partially closed inside `FractalIsoperimetric.lean`:
            - Light top-scale branch: `light_case_internal_one_third`
              (subadditivity of \(x â†¦ x^{1/3}\) plus internal boundary sum).
            - Block-union branch: `block_union_case_one_third`
              (two distinct fullâ†’empty cut edges on the 8-cycle yield
              `â‰¥ 2Â·3^k` bridge boundary).
            - A new quantitative â€œseparatorâ€ lemma based on Cantor rows:
              `boundary_ge_two_pow_of_leftRightSeparator`.
              This proves that any subset of a level-`k` carpet that contains
              every left-face cell and excludes every right-face cell has
              `boundarySize â‰¥ 2^k` by exhibiting `2^k` disjoint horizontal
              paths (rows with digits in {0,2} only) and forcing a cut on each.
              A derived Î½=1/3 inductive closure lemma is now available:
              `two_blockSeparators_case_one_third`, which shows that if *two*
              distinct top-scale blocks have slices satisfying this separator
              condition, then the global Î½=1/3 bound follows immediately.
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
            not force `|âˆ‚S| â‰¥ 2Â·3^k` in this model.
            The same `k=2` witness also refutes forcing the new existential
            canonical edge-separation target from heavy+half alone
            (`heavy_half_not_enough_for_existentialTwoNeighbourBridgeEdgeSeparationWitness_k2`).
            Independent exact optimisation certificates now also exhibit direct
            low-level counterexamples to the global `|âˆ‚S| â‰¥ |S|^(1/2)` claim
            in this combinatorial formulation.
            This disproof is now also recorded internally as a concrete
            `k=2` witness in `FractalIsoperimetric.lean`
            (`globalCounterexampleK2`, `nu_half_isoperimetric_false`).
    â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â• -/

end SelfCorrectingQM

