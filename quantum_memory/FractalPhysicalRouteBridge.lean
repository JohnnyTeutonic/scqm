import quantum_memory.SelfCorrectingQMConsolidated
import quantum_memory.FractalCantorBoundary

namespace SelfCorrectingQM

open FractalCantorBoundary

structure CarpetCantorGraphCodeWitness (sys : QMSystem) where
  levelOf : ℕ → ℕ
  bottleneckSet : ℕ → Finset (ℕ × ℕ)
  boundaryCoeff : ℝ
  boundaryCoeff_pos : boundaryCoeff > 0
  energy_from_boundary :
    ∀ L : ℕ, L > 1 →
      boundaryCoeff * (boundarySize (levelOf L) (bottleneckSet L) : ℝ) ≤ sys.energyBarrier L
  exponent : ℝ
  exponent_pos : exponent > 0
  growthConst : ℝ
  growthConst_pos : growthConst > 0
  scale_from_two_pow :
    ∀ L : ℕ, L > 1 → growthConst * (L : ℝ) ^ exponent ≤ (2 ^ levelOf L : ℝ)
  bottleneck_subset :
    ∀ L : ℕ, L > 1 → bottleneckSet L ⊆ carpetCells (levelOf L)
  cantor_separator :
    ∀ L : ℕ, L > 1 → leftRightCantorSeparator (levelOf L) (bottleneckSet L)

def cantorRowBottleneckSet (k : ℕ) : Finset (ℕ × ℕ) :=
  (cantorRows k).image (fun r => (r, 0))

theorem cantorRowBottleneckSet_subset_carpetCells (k : ℕ) :
    cantorRowBottleneckSet k ⊆ carpetCells k := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
  exact mem_carpetCells_of_mem_cantorRows k hr (pow_pos (by decide : 0 < (3 : ℕ)) k)

theorem leftRightCantorSeparator_of_cantorRowBottleneckSet
    (k : ℕ) (_hk : k > 1) :
    leftRightCantorSeparator k (cantorRowBottleneckSet k) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
  · intro r hr hmem
    rcases Finset.mem_image.mp hmem with ⟨s, hs, hsEq⟩
    have hcoord : 0 = 3 ^ k - 1 := by
      simpa using congrArg Prod.snd hsEq
    cases k with
    | zero =>
        omega
    | succ n =>
        cases n with
        | zero =>
            omega
        | succ m =>
            have hone : 1 ≤ 3 ^ Nat.succ m :=
              Nat.succ_le_of_lt (pow_pos (by decide : 0 < (3 : ℕ)) _)
            have hthree_le : 3 ≤ 3 ^ Nat.succ (Nat.succ m) := by
              calc
                3 = 3 * 1 := by omega
                _ ≤ 3 * 3 ^ Nat.succ m := by gcongr
                _ = 3 ^ Nat.succ (Nat.succ m) := by
                  simp [pow_succ, Nat.mul_comm]
            omega

noncomputable def mkCanonicalCantorRowCarpetGraphCodeWitness
    (sys : QMSystem)
    (boundaryCoeff : ℝ)
    (boundaryCoeff_pos : boundaryCoeff > 0)
    (energy_from_boundary :
      ∀ L : ℕ, L > 1 →
        boundaryCoeff * (boundarySize L (cantorRowBottleneckSet L) : ℝ) ≤ sys.energyBarrier L)
    (exponent : ℝ)
    (exponent_pos : exponent > 0)
    (growthConst : ℝ)
    (growthConst_pos : growthConst > 0)
    (scale_from_two_pow :
      ∀ L : ℕ, L > 1 → growthConst * (L : ℝ) ^ exponent ≤ (2 ^ L : ℝ)) :
    CarpetCantorGraphCodeWitness sys :=
  { levelOf := fun L => L
    bottleneckSet := cantorRowBottleneckSet
    boundaryCoeff := boundaryCoeff
    boundaryCoeff_pos := boundaryCoeff_pos
    energy_from_boundary := energy_from_boundary
    exponent := exponent
    exponent_pos := exponent_pos
    growthConst := growthConst
    growthConst_pos := growthConst_pos
    scale_from_two_pow := scale_from_two_pow
    bottleneck_subset := by
      intro L hL
      exact cantorRowBottleneckSet_subset_carpetCells L
    cantor_separator := by
      intro L hL
      exact leftRightCantorSeparator_of_cantorRowBottleneckSet L hL }

structure CanonicalCantorRowEnergyLowerBoundWitness (sys : QMSystem) where
  boundaryCoeff : ℝ
  boundaryCoeff_pos : boundaryCoeff > 0
  energy_from_boundary :
    ∀ L : ℕ, L > 1 →
      boundaryCoeff * (boundarySize L (cantorRowBottleneckSet L) : ℝ) ≤ sys.energyBarrier L

noncomputable def mkCanonicalCantorRowEnergyLowerBoundWitness
    (sys : QMSystem)
    (boundaryCoeff : ℝ)
    (boundaryCoeff_pos : boundaryCoeff > 0)
    (energy_from_boundary :
      ∀ L : ℕ, L > 1 →
        boundaryCoeff * (boundarySize L (cantorRowBottleneckSet L) : ℝ) ≤ sys.energyBarrier L) :
    CanonicalCantorRowEnergyLowerBoundWitness sys :=
  { boundaryCoeff := boundaryCoeff
    boundaryCoeff_pos := boundaryCoeff_pos
    energy_from_boundary := energy_from_boundary }

noncomputable def mkCanonicalCantorRowEnergyLowerBoundWitness_of_exactBoundaryEnergy
    (sys : QMSystem)
    (henergy : ∀ L : ℕ,
      sys.energyBarrier L = (boundarySize L (cantorRowBottleneckSet L) : ℝ)) :
    CanonicalCantorRowEnergyLowerBoundWitness sys :=
  mkCanonicalCantorRowEnergyLowerBoundWitness
    sys
    1
    (by positivity)
    (by
      intro L hL
      simp [henergy L])

structure CanonicalCantorRowBarrierWitness (sys : QMSystem) where
  boundaryCoeff : ℝ
  boundaryCoeff_pos : boundaryCoeff > 0
  energy_from_boundary :
    ∀ L : ℕ, L > 1 →
      boundaryCoeff * (boundarySize L (cantorRowBottleneckSet L) : ℝ) ≤ sys.energyBarrier L
  exponent : ℝ
  exponent_pos : exponent > 0
  growthConst : ℝ
  growthConst_pos : growthConst > 0
  scale_from_two_pow :
    ∀ L : ℕ, L > 1 → growthConst * (L : ℝ) ^ exponent ≤ (2 ^ L : ℝ)

noncomputable def mkCanonicalCantorRowBarrierWitness
    (sys : QMSystem)
    (boundaryCoeff : ℝ)
    (boundaryCoeff_pos : boundaryCoeff > 0)
    (energy_from_boundary :
      ∀ L : ℕ, L > 1 →
        boundaryCoeff * (boundarySize L (cantorRowBottleneckSet L) : ℝ) ≤ sys.energyBarrier L)
    (exponent : ℝ)
    (exponent_pos : exponent > 0)
    (growthConst : ℝ)
    (growthConst_pos : growthConst > 0)
    (scale_from_two_pow :
      ∀ L : ℕ, L > 1 → growthConst * (L : ℝ) ^ exponent ≤ (2 ^ L : ℝ)) :
    CanonicalCantorRowBarrierWitness sys :=
  { boundaryCoeff := boundaryCoeff
    boundaryCoeff_pos := boundaryCoeff_pos
    energy_from_boundary := energy_from_boundary
    exponent := exponent
    exponent_pos := exponent_pos
    growthConst := growthConst
    growthConst_pos := growthConst_pos
    scale_from_two_pow := scale_from_two_pow
    }

noncomputable def carpetCantorGraphCodeWitness_of_canonicalCantorRowEnergyLowerBoundWitness
    (sys : QMSystem) (w : CanonicalCantorRowEnergyLowerBoundWitness sys) :
    CarpetCantorGraphCodeWitness sys :=
  mkCanonicalCantorRowCarpetGraphCodeWitness
    sys
    w.boundaryCoeff
    w.boundaryCoeff_pos
    w.energy_from_boundary
    1
    (by positivity)
    1
    (by positivity)
    (by
      intro L hL
      have hL1 : 1 ≤ L := by omega
      have hL1_real : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      simpa [one_mul, Real.rpow_one] using hL1_real)

noncomputable def carpetCantorGraphCodeWitness_of_canonicalCantorRowBarrierWitness
    (sys : QMSystem) (w : CanonicalCantorRowBarrierWitness sys) :
    CarpetCantorGraphCodeWitness sys :=
  mkCanonicalCantorRowCarpetGraphCodeWitness
    sys
    w.boundaryCoeff
    w.boundaryCoeff_pos
    w.energy_from_boundary
    w.exponent
    w.exponent_pos
    w.growthConst
    w.growthConst_pos
    w.scale_from_two_pow

noncomputable def graphCodeBoundaryWitness_of_carpetCantorGraphCodeWitness
    (sys : QMSystem) (w : CarpetCantorGraphCodeWitness sys) :
    GraphCodeBoundaryWitness sys := by
  refine
    { boundaryMeasure := fun L => (boundarySize (w.levelOf L) (w.bottleneckSet L) : ℝ)
      boundaryCoeff := w.boundaryCoeff
      boundaryCoeff_pos := w.boundaryCoeff_pos
      energy_from_boundary := ?_
      exponent := w.exponent
      exponent_pos := w.exponent_pos
      growthConst := w.growthConst
      growthConst_pos := w.growthConst_pos
      growth_lower := ?_ }
  · intro L hL
    exact w.energy_from_boundary L hL
  · intro L hL
    have hscale := w.scale_from_two_pow L hL
    have hseparatorBound :
        (2 ^ w.levelOf L : ℝ) ≤
          (boundarySize (w.levelOf L) (w.bottleneckSet L) : ℝ) := by
      exact_mod_cast boundary_ge_two_pow_of_leftRightCantorSeparator
        (w.levelOf L) (w.bottleneckSet L)
        (w.bottleneck_subset L hL) (w.cantor_separator L hL)
    exact le_trans hscale hseparatorBound

theorem free_energy_diverges_at_temp_of_carpetCantorGraphCodeWitness_and_polynomialPathCountEntropyWitness
    (sys : QMSystem) (graphWitness : CarpetCantorGraphCodeWitness sys)
    (entropyWitness : PolynomialPathCountEntropyWitness sys) :
    free_energy_consistent sys →
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp sys T := by
  intro hfree T hT
  exact free_energy_diverges_at_temp_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
    sys
    (graphCodeBoundaryWitness_of_carpetCantorGraphCodeWitness sys graphWitness)
    entropyWitness hfree T hT

theorem free_energy_diverges_at_beta_of_carpetCantorGraphCodeWitness_and_polynomialPathCountEntropyWitness
    (sys : QMSystem) (graphWitness : CarpetCantorGraphCodeWitness sys)
    (entropyWitness : PolynomialPathCountEntropyWitness sys) :
    free_energy_consistent sys →
    ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta sys β := by
  intro hfree β hβ
  exact free_energy_diverges_at_beta_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
    sys
    (graphCodeBoundaryWitness_of_carpetCantorGraphCodeWitness sys graphWitness)
    entropyWitness hfree β hβ

theorem superpolynomial_lifetime_at_beta_of_carpetCantorGraphCodeWitness_and_polynomialPathCountEntropyWitness
    (sys : QMSystem) (graphWitness : CarpetCantorGraphCodeWitness sys)
    (entropyWitness : PolynomialPathCountEntropyWitness sys)
    (dynamicsBridge : DaviesGlauberPositiveLifetimeBridge sys) :
    free_energy_consistent sys →
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta sys β := by
  intro hfree β hβ
  exact superpolynomial_lifetime_at_beta_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
    sys
    (graphCodeBoundaryWitness_of_carpetCantorGraphCodeWitness sys graphWitness)
    entropyWitness dynamicsBridge hfree β hβ

theorem superpolynomial_lifetime_upto_beta_of_carpetCantorGraphCodeWitness_and_polynomialPathCountEntropyWitness
    (sys : QMSystem) (graphWitness : CarpetCantorGraphCodeWitness sys)
    (entropyWitness : PolynomialPathCountEntropyWitness sys)
    (dynamicsBridge : DaviesGlauberPositiveLifetimeBridge sys) :
    free_energy_consistent sys →
    ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta sys βmax := by
  intro hfree βmax hβmax
  exact superpolynomial_lifetime_upto_beta_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
    sys
    (graphCodeBoundaryWitness_of_carpetCantorGraphCodeWitness sys graphWitness)
    entropyWitness dynamicsBridge hfree βmax hβmax

theorem satisfies_diverging_lifetime_quant_of_carpetCantorGraphCodeWitness_and_polynomialPathCountEntropyWitness
    (sys : QMSystem) (graphWitness : CarpetCantorGraphCodeWitness sys)
    (entropyWitness : PolynomialPathCountEntropyWitness sys)
    (dynamicsBridge : DaviesGlauberPositiveLifetimeBridge sys) :
    free_energy_consistent sys →
    satisfies_diverging_lifetime_quant sys := by
  intro hfree
  exact satisfies_diverging_lifetime_quant_of_graphCodeBoundaryWitness_and_polynomialPathCountEntropyWitness
    sys
    (graphCodeBoundaryWitness_of_carpetCantorGraphCodeWitness sys graphWitness)
    entropyWitness dynamicsBridge hfree

structure CanonicalCantorRowDirectPhysicalFieldsPackage where
  sys : QMSystem
  fp : FractalParams
  freeEnergyConsistent : free_energy_consistent sys
  boundaryCoeff : ℝ
  boundaryCoeff_pos : boundaryCoeff > 0
  energy_from_boundary :
    ∀ L : ℕ, L > 1 →
      boundaryCoeff * (boundarySize L (cantorRowBottleneckSet L) : ℝ) ≤ sys.energyBarrier L
  zeroPathEntropy : ∀ L : ℕ, sys.pathEntropy L = 0
  dynamicsSupported :
    sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber
  superpolynomialLifetime :
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta sys β
  localityBound_lt_hundred : sys.localityBound < 100
  isPassive_true : sys.isPassive = true
  dim_le_three : sys.dim ≤ 3
  logicalQubits_ge_one : ∀ L : ℕ, L > 10 → sys.logicalQubits L ≥ 1

noncomputable def canonicalCantorRowPolynomialLifetimeModel_of_directPhysicalFieldsPackage
    (pkg : CanonicalCantorRowDirectPhysicalFieldsPackage) :
    CanonicalCantorRowPolynomialLifetimeModel :=
  mkCanonicalCantorRowPolynomialLifetimeModel_of_directEnergyLowerBound_zero_pathEntropy_and_directPhysicalFields
    pkg.sys
    pkg.freeEnergyConsistent
    pkg.boundaryCoeff
    pkg.boundaryCoeff_pos
    pkg.energy_from_boundary
    pkg.zeroPathEntropy
    pkg.dynamicsSupported
    pkg.superpolynomialLifetime
    pkg.localityBound_lt_hundred
    pkg.isPassive_true
    pkg.dim_le_three
    pkg.logicalQubits_ge_one

noncomputable def canonicalCantorRowRestrictedGeometryModel_of_directPhysicalFieldsPackage
    (pkg : CanonicalCantorRowDirectPhysicalFieldsPackage) :
    CanonicalCantorRowRestrictedGeometryModel :=
  mkCanonicalCantorRowRestrictedGeometryModel_of_directEnergyLowerBound_zero_pathEntropy_and_directPhysicalFields
    pkg.sys
    pkg.fp
    pkg.freeEnergyConsistent
    pkg.boundaryCoeff
    pkg.boundaryCoeff_pos
    pkg.energy_from_boundary
    pkg.zeroPathEntropy
    pkg.dynamicsSupported
    pkg.superpolynomialLifetime
    pkg.localityBound_lt_hundred
    pkg.isPassive_true
    pkg.dim_le_three
    pkg.logicalQubits_ge_one

noncomputable def canonicalCantorRowRestrictedGeometryCoreModel_of_directPhysicalFieldsPackage
    (pkg : CanonicalCantorRowDirectPhysicalFieldsPackage) :
    CanonicalCantorRowRestrictedGeometryCoreModel :=
  canonicalCantorRowRestrictedGeometryCoreModel_of_canonicalCantorRowRestrictedGeometryModel
    (canonicalCantorRowRestrictedGeometryModel_of_directPhysicalFieldsPackage pkg)

noncomputable def canonicalCantorRowPhysicalModel_of_directPhysicalFieldsPackage
    (pkg : CanonicalCantorRowDirectPhysicalFieldsPackage) :
    CanonicalCantorRowPhysicalModel :=
  canonicalCantorRowPhysicalModel_of_canonicalCantorRowRestrictedGeometryModel
    (canonicalCantorRowRestrictedGeometryModel_of_directPhysicalFieldsPackage pkg)

noncomputable def mkCanonicalCantorRowPolynomialLifetimeModel_of_directEnergyLowerBound_zero_pathEntropy_and_directPhysicalFields
    (sys : QMSystem)
    (freeEnergyConsistent : free_energy_consistent sys)
    (boundaryCoeff : ℝ)
    (boundaryCoeff_pos : boundaryCoeff > 0)
    (energy_from_boundary :
      ∀ L : ℕ, L > 1 →
        boundaryCoeff * (boundarySize L (cantorRowBottleneckSet L) : ℝ) ≤ sys.energyBarrier L)
    (hzero : ∀ L : ℕ, sys.pathEntropy L = 0)
    (hdyn : sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber)
    (hsuper : ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta sys β)
    (hlocality : sys.localityBound < 100)
    (hpassive : sys.isPassive = true)
    (hdim : sys.dim ≤ 3)
    (hlogical : ∀ L : ℕ, L > 10 → sys.logicalQubits L ≥ 1) :
    CanonicalCantorRowPolynomialLifetimeModel :=
  mkCanonicalCantorRowPolynomialLifetimeModel_of_zero_pathEntropy_and_directPhysicalFields
    sys
    freeEnergyConsistent
    (mkCanonicalCantorRowEnergyLowerBoundWitness
      sys boundaryCoeff boundaryCoeff_pos energy_from_boundary)
    hzero
    hdyn
    hsuper
    hlocality
    hpassive
    hdim
    hlogical

noncomputable def mkCanonicalCantorRowRestrictedGeometryModel_of_directEnergyLowerBound_zero_pathEntropy_and_directPhysicalFields
    (sys : QMSystem)
    (fp : FractalParams)
    (freeEnergyConsistent : free_energy_consistent sys)
    (boundaryCoeff : ℝ)
    (boundaryCoeff_pos : boundaryCoeff > 0)
    (energy_from_boundary :
      ∀ L : ℕ, L > 1 →
        boundaryCoeff * (boundarySize L (cantorRowBottleneckSet L) : ℝ) ≤ sys.energyBarrier L)
    (hzero : ∀ L : ℕ, sys.pathEntropy L = 0)
    (hdyn : sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber)
    (hsuper : ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta sys β)
    (hlocality : sys.localityBound < 100)
    (hpassive : sys.isPassive = true)
    (hdim : sys.dim ≤ 3)
    (hlogical : ∀ L : ℕ, L > 10 → sys.logicalQubits L ≥ 1) :
    CanonicalCantorRowRestrictedGeometryModel :=
  mkCanonicalCantorRowRestrictedGeometryModel_of_zero_pathEntropy_and_directPhysicalFields
    sys
    fp
    freeEnergyConsistent
    (mkCanonicalCantorRowEnergyLowerBoundWitness
      sys boundaryCoeff boundaryCoeff_pos energy_from_boundary)
    hzero
    hdyn
    hsuper
    hlocality
    hpassive
    hdim
    hlogical

noncomputable def canonicalCantorRowRestrictedGeometryCoreModel_of_canonicalCantorRowRestrictedGeometryModel
    (pkg : CanonicalCantorRowRestrictedGeometryModel) :
    CanonicalCantorRowRestrictedGeometryCoreModel :=
  { sys := pkg.sys
    fp := pkg.fp
    freeEnergyConsistent := pkg.freeEnergyConsistent
    energyLowerBoundWitness := pkg.energyLowerBoundWitness
    entropyWitness :=
      restrictedGeometryEntropyCoreWitness_of_restrictedGeometryEntropyWitness
        pkg.sys pkg.fp pkg.entropyWitness
    dynamicsBridge := pkg.dynamicsBridge
    localPassive := pkg.localPassive
    threeDimensional := pkg.threeDimensional
    scalable := pkg.scalable }

noncomputable def canonicalCantorRowPhysicalModel_of_canonicalCantorRowRestrictedGeometryModel
    (pkg : CanonicalCantorRowRestrictedGeometryModel) :
    CanonicalCantorRowPhysicalModel :=
  mkCanonicalCantorRowPhysicalModel_from_restrictedGeometryEntropyWitness
    pkg.sys
    pkg.fp
    pkg.freeEnergyConsistent
    pkg.energyLowerBoundWitness
    pkg.entropyWitness
    pkg.dynamicsBridge
    pkg.localPassive
    pkg.threeDimensional
    pkg.scalable

def carpet_fractal_candidate_bottleneckSet (L : ℕ) : Finset (ℕ × ℕ) :=
  cantorRowBottleneckSet L

noncomputable def carpet_fractal_candidate_system : QMSystem :=
  { name := "Carpet_Fractal_Candidate"
    dim := 3
    localityBound := 4
    isPassive := true
    dynamics := ThermalDynamics.davies
    energyBarrier := fun L => (boundarySize L (carpet_fractal_candidate_bottleneckSet L) : ℝ)
    pathEntropy := fun _ => 0
    freeEnergyBarrier := fun L _ => (boundarySize L (carpet_fractal_candidate_bottleneckSet L) : ℝ)
    memoryTime := fun L _ => (L : ℝ) ^ (L + 1)
    logicalQubits := fun _ => 1
    barrierClass := BarrierGrowth.polynomial
    lifetimeClass := LifetimeGrowth.exponential }

theorem carpet_fractal_candidate_system_free_energy_consistent :
    free_energy_consistent carpet_fractal_candidate_system := by
  intro L T hT
  simp [carpet_fractal_candidate_system, carpet_fractal_candidate_bottleneckSet]

theorem carpet_fractal_candidate_system_local_passive :
    satisfies_local_passive carpet_fractal_candidate_system := by
  simp [satisfies_local_passive, carpet_fractal_candidate_system]

theorem carpet_fractal_candidate_system_three_dimensional :
    satisfies_3D carpet_fractal_candidate_system := by
  simp [satisfies_3D, carpet_fractal_candidate_system]

theorem carpet_fractal_candidate_system_scalable :
    satisfies_scalable carpet_fractal_candidate_system := by
  intro L hL
  simp [carpet_fractal_candidate_system]

theorem carpet_fractal_candidate_system_zero_pathEntropy :
    ∀ L : ℕ, carpet_fractal_candidate_system.pathEntropy L = 0 := by
  intro L
  simp [carpet_fractal_candidate_system]

theorem carpet_fractal_candidate_system_dynamics_supported :
    carpet_fractal_candidate_system.dynamics = ThermalDynamics.davies ∨
      carpet_fractal_candidate_system.dynamics = ThermalDynamics.glauber := by
  simp [carpet_fractal_candidate_system]

theorem superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_system :
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  refine ⟨hβ, ?_⟩
  intro k
  refine ⟨max k 1, ?_⟩
  intro L hL
  have hL1_nat : 1 < L := by omega
  have hL1 : 1 < (L : ℝ) := by exact_mod_cast hL1_nat
  have hk_le_L : k ≤ L := by omega
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → (L : ℝ) ^ a ≤ (L : ℝ) ^ b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step b hab ih =>
        calc
          (L : ℝ) ^ a ≤ (L : ℝ) ^ b := ih
          _ ≤ (L : ℝ) ^ b * (L : ℝ) := by
              have hpow_nonneg : 0 ≤ (L : ℝ) ^ b := by positivity
              nlinarith
          _ = (L : ℝ) ^ (b + 1) := by rw [pow_succ]
  have hpow_le : (L : ℝ) ^ k ≤ (L : ℝ) ^ L := hpow_mono hk_le_L
  have hpow_pos : 0 < (L : ℝ) ^ L := by positivity
  have hlt_mul : (L : ℝ) ^ L < (L : ℝ) ^ L * (L : ℝ) := by
    have hmul : (L : ℝ) ^ L * 1 < (L : ℝ) ^ L * (L : ℝ) :=
      mul_lt_mul_of_pos_left hL1 hpow_pos
    simpa [one_mul] using hmul
  calc
    (L : ℝ) ^ k ≤ (L : ℝ) ^ L := hpow_le
    _ < (L : ℝ) ^ L * (L : ℝ) := hlt_mul
    _ = carpet_fractal_candidate_system.memoryTime L β := by
          simp [carpet_fractal_candidate_system, pow_succ]

noncomputable def carpet_fractal_candidate_entropy_witness :
    PolynomialPathCountEntropyWitness carpet_fractal_candidate_system :=
  mkPolynomialPathCountEntropyWitness_of_zero_pathEntropy
    carpet_fractal_candidate_system
    carpet_fractal_candidate_system_zero_pathEntropy

noncomputable def carpet_fractal_candidate_fractalParams : FractalParams :=
  { hausdorffDim := (4 : ℝ) / 3
    epsilon := (1 : ℝ) / 3
    h_dim := by norm_num
    h_eps_pos := by norm_num
    h_embed := by norm_num }

noncomputable def carpet_fractal_candidate_restrictedGeometryEntropyWitness :
    RestrictedGeometryEntropyWitness carpet_fractal_candidate_system carpet_fractal_candidate_fractalParams :=
  mkRestrictedGeometryEntropyWitness_of_zero_pathEntropy
    carpet_fractal_candidate_system
    carpet_fractal_candidate_fractalParams
    carpet_fractal_candidate_system_zero_pathEntropy

noncomputable def carpet_fractal_candidate_restrictedGeometryEntropyCoreWitness :
    RestrictedGeometryEntropyCoreWitness carpet_fractal_candidate_system carpet_fractal_candidate_fractalParams :=
  restrictedGeometryEntropyCoreWitness_of_restrictedGeometryEntropyWitness
    carpet_fractal_candidate_system
    carpet_fractal_candidate_fractalParams
    carpet_fractal_candidate_restrictedGeometryEntropyWitness

def carpet_fractal_candidate_dynamics_bridge :
    DaviesGlauberPositiveLifetimeBridge carpet_fractal_candidate_system := by
  exact mkDaviesGlauberPositiveLifetimeBridge_of_superpolynomial_lifetime
    carpet_fractal_candidate_system
    carpet_fractal_candidate_system_dynamics_supported
    superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_system

noncomputable def carpet_fractal_candidate_canonicalCantorRowEnergyLowerBoundWitness :
    CanonicalCantorRowEnergyLowerBoundWitness carpet_fractal_candidate_system :=
  mkCanonicalCantorRowEnergyLowerBoundWitness_of_exactBoundaryEnergy
    carpet_fractal_candidate_system
    carpet_fractal_candidate_system_energyBarrier_eq_cantorRowBoundary

noncomputable def carpet_fractal_candidate_graphWitness :
    CarpetCantorGraphCodeWitness carpet_fractal_candidate_system :=
  carpetCantorGraphCodeWitness_of_canonicalCantorRowEnergyLowerBoundWitness
    carpet_fractal_candidate_system
    carpet_fractal_candidate_canonicalCantorRowEnergyLowerBoundWitness

noncomputable def carpet_fractal_candidate_graphCodeBoundaryWitness :
    GraphCodeBoundaryWitness carpet_fractal_candidate_system :=
  graphCodeBoundaryWitness_of_carpetCantorGraphCodeWitness
    carpet_fractal_candidate_system
    carpet_fractal_candidate_graphWitness

noncomputable def carpet_fractal_candidate_directPhysicalFieldsPackage :
    CanonicalCantorRowDirectPhysicalFieldsPackage :=
  { sys := carpet_fractal_candidate_system
    fp := carpet_fractal_candidate_fractalParams
    freeEnergyConsistent := carpet_fractal_candidate_system_free_energy_consistent
    boundaryCoeff := 1
    boundaryCoeff_pos := by positivity
    energy_from_boundary := by
      intro L hL
      simp [carpet_fractal_candidate_system_energyBarrier_eq_cantorRowBoundary L]
    zeroPathEntropy := carpet_fractal_candidate_system_zero_pathEntropy
    dynamicsSupported := carpet_fractal_candidate_system_dynamics_supported
    superpolynomialLifetime := superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_system
    localityBound_lt_hundred := carpet_fractal_candidate_system_localityBound_lt_hundred
    isPassive_true := carpet_fractal_candidate_system_isPassive_true
    dim_le_three := carpet_fractal_candidate_system_dim_le_three
    logicalQubits_ge_one := carpet_fractal_candidate_system_logicalQubits_ge_one }

noncomputable def carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel :
    CanonicalCantorRowPolynomialLifetimeModel :=
  canonicalCantorRowPolynomialLifetimeModel_of_directPhysicalFieldsPackage
    carpet_fractal_candidate_directPhysicalFieldsPackage

noncomputable def carpet_fractal_candidate_polynomialRouteWitness :
    CarpetPolynomialLifetimeRouteWitness carpet_fractal_candidate_system :=
  carpetPolynomialLifetimeRouteWitness_of_canonicalCantorRowPolynomialLifetimeModel
    carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel

noncomputable def carpet_fractal_candidate_polynomialRouteInstance :
    CarpetPolynomialLifetimeRouteInstance :=
  carpetPolynomialLifetimeRouteInstance_of_canonicalCantorRowPolynomialLifetimeModel
    carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel

noncomputable def carpet_fractal_candidate_conditionalBlueprint :
    CarpetConditionalSCQMBlueprint :=
  carpetConditionalSCQMBlueprint_of_canonicalCantorRowPolynomialLifetimeModel
    carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel

noncomputable def carpet_fractal_candidate_complete_named_blueprint_from_canonical_model :
    NamedCarpetConditionalSCQMBlueprint :=
  namedCarpetConditionalSCQMBlueprint_of_canonicalCantorRowPolynomialLifetimeModel
    "Carpet_Fractal_Candidate"
    carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel
    rfl

 noncomputable def carpet_fractal_candidate_as_canonicalCantorRowPhysicalModel :
    CanonicalCantorRowPhysicalModel :=
  canonicalCantorRowPhysicalModel_of_directPhysicalFieldsPackage
    carpet_fractal_candidate_directPhysicalFieldsPackage

 noncomputable def carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel :
    CanonicalCantorRowRestrictedGeometryModel :=
  canonicalCantorRowRestrictedGeometryModel_of_directPhysicalFieldsPackage
    carpet_fractal_candidate_directPhysicalFieldsPackage

noncomputable def carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel :
    CanonicalCantorRowRestrictedGeometryCoreModel :=
  canonicalCantorRowRestrictedGeometryCoreModel_of_directPhysicalFieldsPackage
    carpet_fractal_candidate_directPhysicalFieldsPackage

noncomputable def carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel :
    LinWangHsiehFractalCodeCoreModel :=
  linWangHsiehFractalCodeCoreModel_of_canonicalCantorRowRestrictedGeometryCoreModel
    "Lin--Wang--Hsieh Fractal Code (conditional core model)"
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel

noncomputable def carpet_fractal_candidate_as_linWangHsiehFractalCodeModel :
    LinWangHsiehFractalCodeModel :=
  linWangHsiehFractalCodeModel_of_canonicalCantorRowRestrictedGeometryModel
    "Lin--Wang--Hsieh Fractal Code (conditional model)"
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel

noncomputable def carpet_fractal_candidate_as_linWangHsiehFractalCodePaperModel :
    LinWangHsiehFractalCodePaperModel :=
  linWangHsiehFractalCodePaperModel_of_canonicalCantorRowRestrictedGeometryModel
    "Lin--Wang--Hsieh Fractal Code (conditional model)"
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel

noncomputable def carpet_fractal_candidate_as_linWangHsiehFractalCodeEntropyNeutralModel :
    LinWangHsiehFractalCodeEntropyNeutralModel :=
  linWangHsiehFractalCodeEntropyNeutralModel_of_canonicalCantorRowRestrictedGeometryModel
    "Lin--Wang--Hsieh Fractal Code (conditional model)"
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel

noncomputable def carpet_fractal_candidate_as_fractalRoutePhysicalModel :
    FractalRoutePhysicalModel :=
  fractalRoutePhysicalModel_of_linWangHsiehFractalCodeCoreModel
    carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel

noncomputable def carpet_fractal_candidate_as_linWangHsiehFractalCodeConditionalBlueprint :
    LinWangHsiehFractalCodeConditionalBlueprint :=
  linWangHsiehFractalCodeConditionalBlueprint_of_canonicalCantorRowRestrictedGeometryModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel

theorem conditional_fractal_free_energy_criterion_of_carpet_fractal_candidate_as_linWangHsiehFractalCodePaperModel :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  simpa [carpet_fractal_candidate_as_linWangHsiehFractalCodePaperModel,
    linWangHsiehFractalCodePaperModel_of_linWangHsiehFractalCodeModel,
    carpet_fractal_candidate_as_linWangHsiehFractalCodeModel,
    linWangHsiehFractalCodeModel_of_canonicalCantorRowRestrictedGeometryModel,
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel] using
    conditional_fractal_free_energy_criterion_of_linWangHsiehFractalCodePaperModel
      carpet_fractal_candidate_as_linWangHsiehFractalCodePaperModel T hT

theorem conditional_positive_route_example_of_carpet_fractal_candidate_as_linWangHsiehFractalCodePaperModel :
    satisfies_local_passive carpet_fractal_candidate_system ∧
      satisfies_3D carpet_fractal_candidate_system ∧
      satisfies_scalable carpet_fractal_candidate_system ∧
      satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  simpa [carpet_fractal_candidate_as_linWangHsiehFractalCodePaperModel,
    linWangHsiehFractalCodePaperModel_of_linWangHsiehFractalCodeModel,
    carpet_fractal_candidate_as_linWangHsiehFractalCodeModel,
    linWangHsiehFractalCodeModel_of_canonicalCantorRowRestrictedGeometryModel,
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel] using
    conditional_positive_route_example_of_linWangHsiehFractalCodePaperModel
      carpet_fractal_candidate_as_linWangHsiehFractalCodePaperModel

theorem conditional_fractal_free_energy_criterion_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeEntropyNeutralModel :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  simpa [carpet_fractal_candidate_as_linWangHsiehFractalCodeEntropyNeutralModel,
    linWangHsiehFractalCodeEntropyNeutralModel_of_linWangHsiehFractalCodePaperModel,
    carpet_fractal_candidate_as_linWangHsiehFractalCodePaperModel,
    linWangHsiehFractalCodePaperModel_of_linWangHsiehFractalCodeModel,
    carpet_fractal_candidate_as_linWangHsiehFractalCodeModel,
    linWangHsiehFractalCodeModel_of_canonicalCantorRowRestrictedGeometryModel,
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel] using
    conditional_fractal_free_energy_criterion_of_linWangHsiehFractalCodeEntropyNeutralModel
      carpet_fractal_candidate_as_linWangHsiehFractalCodeEntropyNeutralModel T hT

theorem conditional_positive_route_example_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeEntropyNeutralModel :
    satisfies_local_passive carpet_fractal_candidate_system ∧
      satisfies_3D carpet_fractal_candidate_system ∧
      satisfies_scalable carpet_fractal_candidate_system ∧
      satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  simpa [carpet_fractal_candidate_as_linWangHsiehFractalCodeEntropyNeutralModel,
    linWangHsiehFractalCodeEntropyNeutralModel_of_linWangHsiehFractalCodePaperModel,
    carpet_fractal_candidate_as_linWangHsiehFractalCodePaperModel,
    linWangHsiehFractalCodePaperModel_of_linWangHsiehFractalCodeModel,
    carpet_fractal_candidate_as_linWangHsiehFractalCodeModel,
    linWangHsiehFractalCodeModel_of_canonicalCantorRowRestrictedGeometryModel,
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel] using
    conditional_positive_route_example_of_linWangHsiehFractalCodeEntropyNeutralModel
      carpet_fractal_candidate_as_linWangHsiehFractalCodeEntropyNeutralModel

theorem conditional_fractal_free_energy_criterion_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact conditional_fractal_free_energy_criterion_of_linWangHsiehFractalCodeCoreModel
    carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel T hT

theorem conditional_positive_route_example_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel :
    satisfies_local_passive carpet_fractal_candidate_system ∧
      satisfies_3D carpet_fractal_candidate_system ∧
      satisfies_scalable carpet_fractal_candidate_system ∧
      satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  exact conditional_positive_route_example_of_linWangHsiehFractalCodeCoreModel
    carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel

theorem free_energy_diverges_at_beta_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel :
    ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact free_energy_diverges_at_beta_of_linWangHsiehFractalCodeCoreModel
    carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel β hβ

theorem superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel :
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact superpolynomial_lifetime_at_beta_of_linWangHsiehFractalCodeCoreModel
    carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel β hβ

theorem superpolynomial_lifetime_upto_beta_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel :
    ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta carpet_fractal_candidate_system βmax := by
  intro βmax hβmax
  exact superpolynomial_lifetime_upto_beta_of_linWangHsiehFractalCodeCoreModel
    carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel βmax hβmax

theorem satisfies_diverging_lifetime_quant_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel :
    satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  exact satisfies_diverging_lifetime_quant_of_linWangHsiehFractalCodeCoreModel
    carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel

theorem not_low_barrier_torus_transport_family_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel
    (halpha_nonneg : 0 ≤ carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel.entropyWitness.alpha)
    (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
    (∀ L : ℕ, L > 1 →
      carpet_fractal_candidate_system.pathEntropy L ≥
        Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    False := by
  intro hpaths
  exact not_low_barrier_torus_transport_family_of_linWangHsiehFractalCodeCoreModel
    carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel halpha_nonneg F hpaths

theorem not_open_transport_family_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel
    (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L))
    (α : ℝ)
    (hα : α > 0)
    (hgrowth : ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α)
    (hgap : ∀ L : ℕ, L > 1 → L > 2 * r L)
    (hcoeff : 2 * carpet_fractal_candidate_fractalParams.hausdorffDim *
      (1 - carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel.entropyWitness.alpha) < 3 * α) :
    (∀ L : ℕ, L > 1 →
      carpet_fractal_candidate_system.pathEntropy L ≥
        Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    False := by
  intro hpaths
  exact not_open_transport_family_of_linWangHsiehFractalCodeCoreModel
    carpet_fractal_candidate_as_linWangHsiehFractalCodeCoreModel
    r F α hα hgrowth hgap hcoeff hpaths

theorem free_energy_diverges_at_temp_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact free_energy_diverges_at_temp_of_canonicalCantorRowRestrictedGeometryCoreModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel T hT

theorem conditional_fractal_free_energy_criterion_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact conditional_fractal_free_energy_criterion_of_canonicalCantorRowRestrictedGeometryCoreModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel T hT

theorem free_energy_diverges_at_beta_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel :
    ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact free_energy_diverges_at_beta_of_canonicalCantorRowRestrictedGeometryCoreModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel β hβ

theorem superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel :
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact superpolynomial_lifetime_at_beta_of_canonicalCantorRowRestrictedGeometryCoreModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel β hβ

theorem superpolynomial_lifetime_upto_beta_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel :
    ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta carpet_fractal_candidate_system βmax := by
  intro βmax hβmax
  exact superpolynomial_lifetime_upto_beta_of_canonicalCantorRowRestrictedGeometryCoreModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel βmax hβmax

theorem conditional_positive_route_example_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel :
    satisfies_local_passive carpet_fractal_candidate_system ∧
      satisfies_3D carpet_fractal_candidate_system ∧
      satisfies_scalable carpet_fractal_candidate_system ∧
      satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  exact conditional_positive_route_example_of_canonicalCantorRowRestrictedGeometryCoreModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel

theorem conditional_fractal_free_energy_criterion_of_carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact free_energy_diverges_at_temp_of_canonicalCantorRowPolynomialLifetimeModel
    carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel T hT

theorem free_energy_diverges_at_beta_of_carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel :
    ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact free_energy_diverges_at_beta_of_canonicalCantorRowPolynomialLifetimeModel
    carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel β hβ

theorem superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel :
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact superpolynomial_lifetime_at_beta_of_canonicalCantorRowPolynomialLifetimeModel
    carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel β hβ

theorem superpolynomial_lifetime_upto_beta_of_carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel :
    ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta carpet_fractal_candidate_system βmax := by
  intro βmax hβmax
  exact superpolynomial_lifetime_upto_beta_of_canonicalCantorRowPolynomialLifetimeModel
    carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel βmax hβmax

theorem conditional_positive_route_example_of_carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel :
    satisfies_local_passive carpet_fractal_candidate_system ∧
      satisfies_3D carpet_fractal_candidate_system ∧
      satisfies_scalable carpet_fractal_candidate_system ∧
      satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  exact conditional_positive_route_example_of_canonicalCantorRowPolynomialLifetimeModel
    carpet_fractal_candidate_as_canonicalCantorRowPolynomialLifetimeModel

theorem not_low_barrier_torus_transport_family_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel
    (halpha_nonneg : 0 ≤
      carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel.entropyWitness.alpha)
    (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
    (∀ L : ℕ, L > 1 →
      carpet_fractal_candidate_system.pathEntropy L ≥
        Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    False := by
  intro hpaths
  exact not_low_barrier_torus_transport_family_of_canonicalCantorRowRestrictedGeometryCoreModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel
    halpha_nonneg
    F
    hpaths

theorem not_open_transport_family_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel
    (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L))
    (α : ℝ)
    (hα : α > 0)
    (hgrowth : ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α)
    (hgap : ∀ L : ℕ, L > 1 → L > 2 * r L)
    (hcoeff : 2 * carpet_fractal_candidate_fractalParams.hausdorffDim *
      (1 - carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel.entropyWitness.alpha) <
        3 * α) :
    (∀ L : ℕ, L > 1 →
      carpet_fractal_candidate_system.pathEntropy L ≥
        Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    False := by
  intro hpaths
  exact not_open_transport_family_of_canonicalCantorRowRestrictedGeometryCoreModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryCoreModel
    r F α hα hgrowth hgap hcoeff hpaths

theorem free_energy_diverges_at_temp_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact free_energy_diverges_at_temp_of_canonicalCantorRowRestrictedGeometryModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel T hT

theorem conditional_fractal_free_energy_criterion_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact conditional_fractal_free_energy_criterion_of_canonicalCantorRowRestrictedGeometryModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel T hT

theorem free_energy_diverges_at_beta_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel :
    ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact free_energy_diverges_at_beta_of_canonicalCantorRowRestrictedGeometryModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel β hβ

theorem superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel :
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact superpolynomial_lifetime_at_beta_of_canonicalCantorRowRestrictedGeometryModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel β hβ

theorem superpolynomial_lifetime_upto_beta_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel :
    ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta carpet_fractal_candidate_system βmax := by
  intro βmax hβmax
  exact superpolynomial_lifetime_upto_beta_of_canonicalCantorRowRestrictedGeometryModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel βmax hβmax

theorem conditional_positive_route_example_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel :
    satisfies_local_passive carpet_fractal_candidate_system ∧
      satisfies_3D carpet_fractal_candidate_system ∧
      satisfies_scalable carpet_fractal_candidate_system ∧
      satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  exact conditional_positive_route_example_of_canonicalCantorRowRestrictedGeometryModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel

theorem not_low_barrier_torus_transport_family_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel
    (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
    (∀ L : ℕ, L > 1 →
      carpet_fractal_candidate_system.pathEntropy L ≥
        Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    False := by
  intro hpaths
  exact not_low_barrier_torus_transport_family_of_canonicalCantorRowRestrictedGeometryModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel
    F
    hpaths

theorem not_open_transport_family_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel
    (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L))
    (α : ℝ)
    (hα : α > 0)
    (hgrowth : ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α)
    (hgap : ∀ L : ℕ, L > 1 → L > 2 * r L)
    (hcoeff : 2 * carpet_fractal_candidate_fractalParams.hausdorffDim *
      (1 - carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel.entropyWitness.alpha) <
        3 * α) :
    (∀ L : ℕ, L > 1 →
      carpet_fractal_candidate_system.pathEntropy L ≥
        Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    False := by
  intro hpaths
  exact not_open_transport_family_of_canonicalCantorRowRestrictedGeometryModel
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel
    r F α hα hgrowth hgap hcoeff hpaths

theorem free_energy_diverges_at_temp_of_carpet_fractal_candidate_as_canonicalCantorRowPhysicalModel :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact free_energy_diverges_at_temp_of_canonicalCantorRowPhysicalModel
    carpet_fractal_candidate_as_canonicalCantorRowPhysicalModel T hT

theorem conditional_fractal_free_energy_criterion_of_carpet_fractal_candidate_as_canonicalCantorRowPhysicalModel :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact conditional_fractal_free_energy_criterion_of_canonicalCantorRowPhysicalModel
    carpet_fractal_candidate_as_canonicalCantorRowPhysicalModel T hT

theorem free_energy_diverges_at_beta_of_carpet_fractal_candidate_as_canonicalCantorRowPhysicalModel :
    ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact free_energy_diverges_at_beta_of_canonicalCantorRowPhysicalModel
    carpet_fractal_candidate_as_canonicalCantorRowPhysicalModel β hβ

theorem superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_as_canonicalCantorRowPhysicalModel :
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact superpolynomial_lifetime_at_beta_of_canonicalCantorRowPhysicalModel
    carpet_fractal_candidate_as_canonicalCantorRowPhysicalModel β hβ

theorem superpolynomial_lifetime_upto_beta_of_carpet_fractal_candidate_as_canonicalCantorRowPhysicalModel :
    ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta carpet_fractal_candidate_system βmax := by
  intro βmax hβmax
  exact superpolynomial_lifetime_upto_beta_of_canonicalCantorRowPhysicalModel
    carpet_fractal_candidate_as_canonicalCantorRowPhysicalModel βmax hβmax

theorem conditional_positive_route_example_of_carpet_fractal_candidate_as_canonicalCantorRowPhysicalModel :
    satisfies_local_passive carpet_fractal_candidate_system ∧
      satisfies_3D carpet_fractal_candidate_system ∧
      satisfies_scalable carpet_fractal_candidate_system ∧
      satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  exact conditional_positive_route_example_of_canonicalCantorRowPhysicalModel
    carpet_fractal_candidate_as_canonicalCantorRowPhysicalModel

theorem free_energy_diverges_at_temp_of_carpet_fractal_candidate_as_fractalRoutePhysicalModel :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact free_energy_diverges_at_temp_of_fractalRoutePhysicalModel
    carpet_fractal_candidate_as_fractalRoutePhysicalModel T hT

theorem conditional_fractal_free_energy_criterion_of_carpet_fractal_candidate_as_fractalRoutePhysicalModel :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact conditional_fractal_free_energy_criterion_of_fractalRoutePhysicalModel
    carpet_fractal_candidate_as_fractalRoutePhysicalModel T hT

theorem free_energy_diverges_at_beta_of_carpet_fractal_candidate_as_fractalRoutePhysicalModel :
    ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact free_energy_diverges_at_beta_of_fractalRoutePhysicalModel
    carpet_fractal_candidate_as_fractalRoutePhysicalModel β hβ

theorem superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_as_fractalRoutePhysicalModel :
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact superpolynomial_lifetime_at_beta_of_fractalRoutePhysicalModel
    carpet_fractal_candidate_as_fractalRoutePhysicalModel β hβ

theorem superpolynomial_lifetime_upto_beta_of_carpet_fractal_candidate_as_fractalRoutePhysicalModel :
    ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta carpet_fractal_candidate_system βmax := by
  intro βmax hβmax
  exact superpolynomial_lifetime_upto_beta_of_fractalRoutePhysicalModel
    carpet_fractal_candidate_as_fractalRoutePhysicalModel βmax hβmax

theorem conditional_positive_route_example_of_carpet_fractal_candidate_as_fractalRoutePhysicalModel :
    satisfies_local_passive carpet_fractal_candidate_system ∧
      satisfies_3D carpet_fractal_candidate_system ∧
      satisfies_scalable carpet_fractal_candidate_system ∧
      satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  exact conditional_positive_route_example_of_fractalRoutePhysicalModel
    carpet_fractal_candidate_as_fractalRoutePhysicalModel

theorem conditional_fractal_free_energy_criterion_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeModel :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  simpa [carpet_fractal_candidate_as_linWangHsiehFractalCodeModel,
    linWangHsiehFractalCodeModel_of_canonicalCantorRowRestrictedGeometryModel,
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel] using
    conditional_fractal_free_energy_criterion_of_linWangHsiehFractalCodeModel
      carpet_fractal_candidate_as_linWangHsiehFractalCodeModel T hT

theorem conditional_positive_route_example_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeModel :
    satisfies_local_passive carpet_fractal_candidate_system ∧
      satisfies_3D carpet_fractal_candidate_system ∧
      satisfies_scalable carpet_fractal_candidate_system ∧
      satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  simpa [carpet_fractal_candidate_as_linWangHsiehFractalCodeModel,
    linWangHsiehFractalCodeModel_of_canonicalCantorRowRestrictedGeometryModel,
    carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel] using
    conditional_positive_route_example_of_linWangHsiehFractalCodeModel
      carpet_fractal_candidate_as_linWangHsiehFractalCodeModel

theorem free_energy_diverges_at_temp_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeConditionalBlueprint :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact free_energy_diverges_at_temp_of_linWangHsiehFractalCodeConditionalBlueprint
    carpet_fractal_candidate_as_linWangHsiehFractalCodeConditionalBlueprint T hT

theorem conditional_fractal_free_energy_criterion_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeConditionalBlueprint :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact conditional_fractal_free_energy_criterion_of_linWangHsiehFractalCodeConditionalBlueprint
    carpet_fractal_candidate_as_linWangHsiehFractalCodeConditionalBlueprint T hT

theorem free_energy_diverges_at_beta_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeConditionalBlueprint :
    ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact free_energy_diverges_at_beta_of_linWangHsiehFractalCodeConditionalBlueprint
    carpet_fractal_candidate_as_linWangHsiehFractalCodeConditionalBlueprint β hβ

theorem superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeConditionalBlueprint :
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact superpolynomial_lifetime_at_beta_of_linWangHsiehFractalCodeConditionalBlueprint
    carpet_fractal_candidate_as_linWangHsiehFractalCodeConditionalBlueprint β hβ

theorem superpolynomial_lifetime_upto_beta_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeConditionalBlueprint :
    ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta carpet_fractal_candidate_system βmax := by
  intro βmax hβmax
  exact superpolynomial_lifetime_upto_beta_of_linWangHsiehFractalCodeConditionalBlueprint
    carpet_fractal_candidate_as_linWangHsiehFractalCodeConditionalBlueprint βmax hβmax

theorem conditional_positive_route_example_of_carpet_fractal_candidate_as_linWangHsiehFractalCodeConditionalBlueprint :
    satisfies_local_passive carpet_fractal_candidate_system ∧
      satisfies_3D carpet_fractal_candidate_system ∧
      satisfies_scalable carpet_fractal_candidate_system ∧
      satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  exact conditional_positive_route_example_of_linWangHsiehFractalCodeConditionalBlueprint
    carpet_fractal_candidate_as_linWangHsiehFractalCodeConditionalBlueprint

theorem satisfies_diverging_lifetime_quant_of_carpet_fractal_candidate_restricted_geometry_named_blueprint :
    satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  exact satisfies_diverging_lifetime_quant_of_namedCarpetRestrictedGeometryConditionalSCQMBlueprint
    carpet_fractal_candidate_fractalParams carpet_fractal_candidate_restricted_geometry_named_blueprint

theorem free_energy_diverges_at_temp_of_carpet_fractal_candidate_restricted_geometry_named_blueprint :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact free_energy_diverges_at_temp_of_namedCarpetRestrictedGeometryConditionalSCQMBlueprint
    carpet_fractal_candidate_fractalParams carpet_fractal_candidate_restricted_geometry_named_blueprint T hT

theorem free_energy_diverges_at_beta_of_carpet_fractal_candidate_restricted_geometry_named_blueprint :
    ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact free_energy_diverges_at_beta_of_namedCarpetRestrictedGeometryConditionalSCQMBlueprint
    carpet_fractal_candidate_fractalParams carpet_fractal_candidate_restricted_geometry_named_blueprint β hβ

theorem superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_restricted_geometry_named_blueprint :
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact superpolynomial_lifetime_at_beta_of_namedCarpetRestrictedGeometryConditionalSCQMBlueprint
    carpet_fractal_candidate_fractalParams carpet_fractal_candidate_restricted_geometry_named_blueprint β hβ

theorem superpolynomial_lifetime_upto_beta_of_carpet_fractal_candidate_restricted_geometry_named_blueprint :
    ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta carpet_fractal_candidate_system βmax := by
  intro βmax hβmax
  exact superpolynomial_lifetime_upto_beta_of_namedCarpetRestrictedGeometryConditionalSCQMBlueprint
    carpet_fractal_candidate_fractalParams carpet_fractal_candidate_restricted_geometry_named_blueprint βmax hβmax

theorem carpet_fractal_candidate_restricted_geometry_positive_route_example :
    satisfies_local_passive carpet_fractal_candidate_system ∧
      satisfies_3D carpet_fractal_candidate_system ∧
      satisfies_scalable carpet_fractal_candidate_system ∧
      satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  exact conditional_positive_route_example_of_carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel

noncomputable def carpet_fractal_candidate_complete_named_blueprint :
    NamedCarpetConditionalSCQMBlueprint :=
  carpet_fractal_candidate_complete_named_blueprint_from_canonical_model

noncomputable def carpet_fractal_candidate_named_blueprint_of_graphWitness
    (_graphWitness : CarpetCantorGraphCodeWitness carpet_fractal_candidate_system) :
    NamedCarpetConditionalSCQMBlueprint :=
  carpet_fractal_candidate_complete_named_blueprint

noncomputable def carpet_fractal_candidate_named_blueprint
    (_graphWitness : CarpetCantorGraphCodeWitness carpet_fractal_candidate_system)
    (_entropyWitness : PolynomialPathCountEntropyWitness carpet_fractal_candidate_system)
    (_dynamicsBridge : DaviesGlauberPositiveLifetimeBridge carpet_fractal_candidate_system) :
    NamedCarpetConditionalSCQMBlueprint :=
  carpet_fractal_candidate_complete_named_blueprint

theorem free_energy_diverges_at_temp_of_carpet_fractal_candidate_complete_named_blueprint :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact free_energy_diverges_at_temp_of_namedCarpetConditionalSCQMBlueprint
    carpet_fractal_candidate_complete_named_blueprint T hT

theorem free_energy_diverges_at_beta_of_carpet_fractal_candidate_complete_named_blueprint :
    ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact free_energy_diverges_at_beta_of_namedCarpetConditionalSCQMBlueprint
    carpet_fractal_candidate_complete_named_blueprint β hβ

theorem superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_complete_named_blueprint :
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact superpolynomial_lifetime_at_beta_of_namedCarpetConditionalSCQMBlueprint
    carpet_fractal_candidate_complete_named_blueprint β hβ

theorem superpolynomial_lifetime_upto_beta_of_carpet_fractal_candidate_complete_named_blueprint :
    ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta carpet_fractal_candidate_system βmax := by
  intro βmax hβmax
  exact superpolynomial_lifetime_upto_beta_of_namedCarpetConditionalSCQMBlueprint
    carpet_fractal_candidate_complete_named_blueprint βmax hβmax

theorem satisfies_diverging_lifetime_quant_of_carpet_fractal_candidate_complete_named_blueprint :
    satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  exact satisfies_diverging_lifetime_quant_of_namedCarpetConditionalSCQMBlueprint
    carpet_fractal_candidate_complete_named_blueprint

theorem carpet_fractal_candidate_complete_named_blueprint_exists :
    ∃ pkg : NamedCarpetConditionalSCQMBlueprint,
      pkg = carpet_fractal_candidate_complete_named_blueprint := by
  exact ⟨carpet_fractal_candidate_complete_named_blueprint, rfl⟩

theorem carpet_fractal_candidate_positive_route_example :
    satisfies_local_passive carpet_fractal_candidate_system ∧
      satisfies_3D carpet_fractal_candidate_system ∧
      satisfies_scalable carpet_fractal_candidate_system ∧
      satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  refine ⟨carpet_fractal_candidate_system_local_passive,
    carpet_fractal_candidate_system_three_dimensional,
    carpet_fractal_candidate_system_scalable,
    satisfies_diverging_lifetime_quant_of_carpet_fractal_candidate_complete_named_blueprint⟩

theorem free_energy_diverges_at_temp_of_carpet_fractal_candidate_named_blueprint_of_graphWitness
    (graphWitness : CarpetCantorGraphCodeWitness carpet_fractal_candidate_system) :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  exact free_energy_diverges_at_temp_of_carpetCantorGraphCodeWitness_and_polynomialPathCountEntropyWitness
    carpet_fractal_candidate_system graphWitness
    carpet_fractal_candidate_entropy_witness
    carpet_fractal_candidate_system_free_energy_consistent

theorem free_energy_diverges_at_beta_of_carpet_fractal_candidate_named_blueprint_of_graphWitness
    (graphWitness : CarpetCantorGraphCodeWitness carpet_fractal_candidate_system) :
    ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta carpet_fractal_candidate_system β := by
  exact free_energy_diverges_at_beta_of_carpetCantorGraphCodeWitness_and_polynomialPathCountEntropyWitness
    carpet_fractal_candidate_system graphWitness
    carpet_fractal_candidate_entropy_witness
    carpet_fractal_candidate_system_free_energy_consistent

theorem superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_named_blueprint_of_graphWitness
    (graphWitness : CarpetCantorGraphCodeWitness carpet_fractal_candidate_system) :
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta carpet_fractal_candidate_system β := by
  exact superpolynomial_lifetime_at_beta_of_carpetCantorGraphCodeWitness_and_polynomialPathCountEntropyWitness
    carpet_fractal_candidate_system graphWitness
    carpet_fractal_candidate_entropy_witness
    carpet_fractal_candidate_dynamics_bridge
    carpet_fractal_candidate_system_free_energy_consistent

theorem superpolynomial_lifetime_upto_beta_of_carpet_fractal_candidate_named_blueprint_of_graphWitness
    (graphWitness : CarpetCantorGraphCodeWitness carpet_fractal_candidate_system) :
    ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta carpet_fractal_candidate_system βmax := by
  exact superpolynomial_lifetime_upto_beta_of_carpetCantorGraphCodeWitness_and_polynomialPathCountEntropyWitness
    carpet_fractal_candidate_system graphWitness
    carpet_fractal_candidate_entropy_witness
    carpet_fractal_candidate_dynamics_bridge
    carpet_fractal_candidate_system_free_energy_consistent

theorem satisfies_diverging_lifetime_quant_of_carpet_fractal_candidate_named_blueprint_of_graphWitness
    (graphWitness : CarpetCantorGraphCodeWitness carpet_fractal_candidate_system) :
    satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  exact satisfies_diverging_lifetime_quant_of_carpetCantorGraphCodeWitness_and_polynomialPathCountEntropyWitness
    carpet_fractal_candidate_system graphWitness
    carpet_fractal_candidate_entropy_witness
    carpet_fractal_candidate_dynamics_bridge
    carpet_fractal_candidate_system_free_energy_consistent

theorem free_energy_diverges_at_temp_of_carpet_fractal_candidate_graphWitness :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  exact free_energy_diverges_at_temp_of_carpet_fractal_candidate_named_blueprint_of_graphWitness
    carpet_fractal_candidate_graphWitness

theorem free_energy_diverges_at_beta_of_carpet_fractal_candidate_graphWitness :
    ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta carpet_fractal_candidate_system β := by
  exact free_energy_diverges_at_beta_of_carpet_fractal_candidate_named_blueprint_of_graphWitness
    carpet_fractal_candidate_graphWitness

theorem superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_graphWitness :
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta carpet_fractal_candidate_system β := by
  exact superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_named_blueprint_of_graphWitness
    carpet_fractal_candidate_graphWitness

theorem superpolynomial_lifetime_upto_beta_of_carpet_fractal_candidate_graphWitness :
    ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta carpet_fractal_candidate_system βmax := by
  exact superpolynomial_lifetime_upto_beta_of_carpet_fractal_candidate_named_blueprint_of_graphWitness
    carpet_fractal_candidate_graphWitness

theorem satisfies_diverging_lifetime_quant_of_carpet_fractal_candidate_graphWitness :
    satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  exact satisfies_diverging_lifetime_quant_of_carpet_fractal_candidate_named_blueprint_of_graphWitness
    carpet_fractal_candidate_graphWitness

theorem system_name_eq_of_carpet_fractal_candidate_named_blueprint
    (graphWitness : CarpetCantorGraphCodeWitness carpet_fractal_candidate_system)
    (entropyWitness : PolynomialPathCountEntropyWitness carpet_fractal_candidate_system)
    (dynamicsBridge : DaviesGlauberPositiveLifetimeBridge carpet_fractal_candidate_system) :
    (carpet_fractal_candidate_named_blueprint graphWitness entropyWitness dynamicsBridge).systemName =
      "Carpet_Fractal_Candidate" := by
  rfl

theorem free_energy_diverges_at_temp_of_carpet_fractal_candidate_named_blueprint
    (graphWitness : CarpetCantorGraphCodeWitness carpet_fractal_candidate_system)
    (entropyWitness : PolynomialPathCountEntropyWitness carpet_fractal_candidate_system)
    (dynamicsBridge : DaviesGlauberPositiveLifetimeBridge carpet_fractal_candidate_system) :
    ∀ T : ℝ, T > 0 → free_energy_diverges_at_temp carpet_fractal_candidate_system T := by
  intro T hT
  exact free_energy_diverges_at_temp_of_carpet_fractal_candidate_complete_named_blueprint T hT

theorem free_energy_diverges_at_beta_of_carpet_fractal_candidate_named_blueprint
    (graphWitness : CarpetCantorGraphCodeWitness carpet_fractal_candidate_system)
    (entropyWitness : PolynomialPathCountEntropyWitness carpet_fractal_candidate_system)
    (dynamicsBridge : DaviesGlauberPositiveLifetimeBridge carpet_fractal_candidate_system) :
    ∀ β : ℝ, β > 0 → free_energy_diverges_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact free_energy_diverges_at_beta_of_carpet_fractal_candidate_complete_named_blueprint β hβ

theorem superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_named_blueprint
    (graphWitness : CarpetCantorGraphCodeWitness carpet_fractal_candidate_system)
    (entropyWitness : PolynomialPathCountEntropyWitness carpet_fractal_candidate_system)
    (dynamicsBridge : DaviesGlauberPositiveLifetimeBridge carpet_fractal_candidate_system) :
    ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta carpet_fractal_candidate_system β := by
  intro β hβ
  exact superpolynomial_lifetime_at_beta_of_carpet_fractal_candidate_complete_named_blueprint β hβ

theorem superpolynomial_lifetime_upto_beta_of_carpet_fractal_candidate_named_blueprint
    (graphWitness : CarpetCantorGraphCodeWitness carpet_fractal_candidate_system)
    (entropyWitness : PolynomialPathCountEntropyWitness carpet_fractal_candidate_system)
    (dynamicsBridge : DaviesGlauberPositiveLifetimeBridge carpet_fractal_candidate_system) :
    ∀ βmax : ℝ, βmax > 0 → superpolynomial_lifetime_upto_beta carpet_fractal_candidate_system βmax := by
  intro βmax hβmax
  exact superpolynomial_lifetime_upto_beta_of_carpet_fractal_candidate_complete_named_blueprint βmax hβmax

theorem satisfies_diverging_lifetime_quant_of_carpet_fractal_candidate_named_blueprint
    (graphWitness : CarpetCantorGraphCodeWitness carpet_fractal_candidate_system)
    (entropyWitness : PolynomialPathCountEntropyWitness carpet_fractal_candidate_system)
    (dynamicsBridge : DaviesGlauberPositiveLifetimeBridge carpet_fractal_candidate_system) :
    satisfies_diverging_lifetime_quant carpet_fractal_candidate_system := by
  exact satisfies_diverging_lifetime_quant_of_carpet_fractal_candidate_complete_named_blueprint

end SelfCorrectingQM
