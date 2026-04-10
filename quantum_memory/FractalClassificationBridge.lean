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
            have hthree_le : 3 ≤ 3 ^ Nat.succ (Nat.succ m) := by
              calc
                3 = 3 * 1 := by omega
                _ ≤ 3 * 3 ^ Nat.succ m := by
                  have : 1 ≤ 3 ^ Nat.succ m := by
                    exact Nat.succ_le_of_lt (pow_pos (by decide : 0 < (3 : ℕ)) _)
                  gcongr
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
      have hsucc_le_pow : ∀ n : ℕ, n.succ ≤ 2 ^ n := by
        intro n
        induction n with
        | zero => norm_num
        | succ n ih =>
            calc
              Nat.succ (Nat.succ n) ≤ 2 * Nat.succ n := by omega
              _ ≤ 2 * 2 ^ n := by gcongr
              _ = 2 ^ Nat.succ n := by simp [pow_succ, Nat.mul_comm]
      have hnat : L ≤ 2 ^ L := by
        cases L with
        | zero => norm_num
        | succ n =>
            calc
              Nat.succ n ≤ 2 ^ n := hsucc_le_pow n
              _ ≤ 2 ^ Nat.succ n := by simp [pow_succ]
      have hreal : (L : ℝ) ≤ (2 ^ L : ℝ) := by
        exact_mod_cast hnat
      simpa [one_mul, Real.rpow_one] using hreal)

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

noncomputable def restrictedGeometryEntropyWitness_of_zeroPathEntropy
    (sys : QMSystem) (fp : FractalParams)
    (hzero : ∀ L : ℕ, sys.pathEntropy L = 0) :
    RestrictedGeometryEntropyWitness sys fp := by
  refine
    { bottleneckRadius := fun _ => 1
      alpha := 0
      alpha_nonneg := by norm_num
      alpha_lt_one := by norm_num
      radius_pos := by
        intro L hL
        norm_num
      radius_lower := by
        intro L hL
        simp
      entropy_upper_from_radius := ?_ }
  intro L hL
  rw [hzero L]
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (Nat.one_le_of_lt hL)
  have hlog_nonneg : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL1
  have hentropy_nonneg : 0 ≤ fractalPlacementEntropy fp (L : ℝ) 1 := by
    have hd : 0 < fp.hausdorffDim := fp.hausdorffDim_pos
    simp [fractalPlacementEntropy, Real.log_one]
    nlinarith
  exact hentropy_nonneg

noncomputable def dynamicsBridge_of_superpolynomialLifetime
    (sys : QMSystem)
    (hdyn : sys.dynamics = ThermalDynamics.davies ∨ sys.dynamics = ThermalDynamics.glauber)
    (hsuper : ∀ β : ℝ, β > 0 → superpolynomial_lifetime_at_beta sys β) :
    DaviesGlauberPositiveLifetimeBridge sys :=
  { dynamics_supported := hdyn
    superpolynomial_of_diverging_free_energy := by
      intro β hβ _
      exact hsuper β hβ }

structure CanonicalCantorRowRestrictedGeometryModel where
  sys : QMSystem
  fp : FractalParams
  freeEnergyConsistent : free_energy_consistent sys
  graphBoundaryWitness : GraphCodeBoundaryWitness sys
  entropyWitness : RestrictedGeometryEntropyWitness sys fp
  dynamicsBridge : DaviesGlauberPositiveLifetimeBridge sys
  localPassive : satisfies_local_passive sys
  threeDimensional : satisfies_3D sys
  scalable : satisfies_scalable sys

noncomputable def canonicalCantorRowRestrictedGeometryModel_of_directPhysicalFieldsPackage
    (pkg : CanonicalCantorRowDirectPhysicalFieldsPackage) :
    CanonicalCantorRowRestrictedGeometryModel :=
  let energyWitness :=
    mkCanonicalCantorRowEnergyLowerBoundWitness
      pkg.sys pkg.boundaryCoeff pkg.boundaryCoeff_pos pkg.energy_from_boundary
  let graphWitness :=
    carpetCantorGraphCodeWitness_of_canonicalCantorRowEnergyLowerBoundWitness
      pkg.sys energyWitness
  { sys := pkg.sys
    fp := pkg.fp
    freeEnergyConsistent := pkg.freeEnergyConsistent
    graphBoundaryWitness := graphCodeBoundaryWitness_of_carpetCantorGraphCodeWitness pkg.sys graphWitness
    entropyWitness :=
      restrictedGeometryEntropyWitness_of_zeroPathEntropy pkg.sys pkg.fp pkg.zeroPathEntropy
    dynamicsBridge :=
      dynamicsBridge_of_superpolynomialLifetime pkg.sys pkg.dynamicsSupported pkg.superpolynomialLifetime
    localPassive := by
      simpa [satisfies_local_passive] using And.intro pkg.localityBound_lt_hundred pkg.isPassive_true
    threeDimensional := pkg.dim_le_three
    scalable := pkg.logicalQubits_ge_one }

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

theorem carpet_fractal_candidate_system_localityBound_lt_hundred :
    carpet_fractal_candidate_system.localityBound < 100 := by
  norm_num [carpet_fractal_candidate_system]

theorem carpet_fractal_candidate_system_isPassive_true :
    carpet_fractal_candidate_system.isPassive = true := by
  rfl

theorem carpet_fractal_candidate_system_dim_le_three :
    carpet_fractal_candidate_system.dim ≤ 3 := by
  norm_num [carpet_fractal_candidate_system]

theorem carpet_fractal_candidate_system_logicalQubits_ge_one :
    ∀ L : ℕ, L > 10 → carpet_fractal_candidate_system.logicalQubits L ≥ 1 := by
  intro L hL
  simp [carpet_fractal_candidate_system]

theorem carpet_fractal_candidate_system_energyBarrier_eq_cantorRowBoundary (L : ℕ) :
    carpet_fractal_candidate_system.energyBarrier L =
      (boundarySize L (cantorRowBottleneckSet L) : ℝ) := by
  rfl

noncomputable def carpet_fractal_candidate_fractalParams : FractalParams :=
  { hausdorffDim := (4 : ℝ) / 3
    epsilon := (1 : ℝ) / 3
    h_dim := by norm_num
    h_eps_pos := by norm_num
    h_embed := by norm_num }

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

noncomputable def carpet_fractal_candidate_as_canonicalCantorRowRestrictedGeometryModel :
    CanonicalCantorRowRestrictedGeometryModel :=
  canonicalCantorRowRestrictedGeometryModel_of_directPhysicalFieldsPackage
    carpet_fractal_candidate_directPhysicalFieldsPackage

theorem conditional_positive_route_example_of_canonicalCantorRowRestrictedGeometryModel
    (pkg : CanonicalCantorRowRestrictedGeometryModel) :
    satisfies_local_passive pkg.sys ∧
      satisfies_3D pkg.sys ∧
      satisfies_scalable pkg.sys ∧
      satisfies_diverging_lifetime_quant pkg.sys := by
  refine ⟨pkg.localPassive, pkg.threeDimensional, pkg.scalable, ?_⟩
  exact satisfies_diverging_lifetime_quant_of_graphCodeBoundaryWitness_and_restrictedGeometryEntropyWitness
    pkg.sys pkg.fp pkg.graphBoundaryWitness pkg.entropyWitness pkg.dynamicsBridge pkg.freeEnergyConsistent

theorem not_low_barrier_torus_transport_family_of_canonicalCantorRowRestrictedGeometryModel
    (pkg : CanonicalCantorRowRestrictedGeometryModel)
    (F : ∀ L : ℕ, A1Localisable.LowBarrierTorusTransportFamily L) :
    (∀ L : ℕ, L > 1 →
      pkg.sys.pathEntropy L ≥
        Real.log (A1Localisable.torus_path_count L (F L).toTransportFamily)) →
    False := by
  intro hpaths
  exact not_restrictedGeometryEntropyWitness_of_low_barrier_torus_family
    pkg.sys pkg.fp pkg.entropyWitness F hpaths

theorem not_open_transport_family_of_canonicalCantorRowRestrictedGeometryModel
    (pkg : CanonicalCantorRowRestrictedGeometryModel)
    (r : ℕ → ℕ) (F : ∀ L : ℕ, A1Localisable.OpenTransportFamily L (r L))
    (α : ℝ)
    (hα : α > 0)
    (hgrowth : ∀ L : ℕ, L > 1 → (((L - 2 * r L : ℕ) : ℝ)) ≥ (L : ℝ) ^ α)
    (hgap : ∀ L : ℕ, L > 1 → L > 2 * r L)
    (hcoeff : 2 * pkg.fp.hausdorffDim * (1 - pkg.entropyWitness.alpha) < 3 * α) :
    (∀ L : ℕ, L > 1 →
      pkg.sys.pathEntropy L ≥
        Real.log (A1Localisable.open_path_count L (r L) (F L))) →
    False := by
  intro hpaths
  exact not_restrictedGeometryEntropyWitness_of_open_transport_family
    pkg.sys pkg.fp pkg.entropyWitness r F α hα hgrowth hgap hcoeff hpaths

end SelfCorrectingQM
