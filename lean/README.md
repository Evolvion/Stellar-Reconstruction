# Lean verification of Paper 5

The proofs accompany [Recovering a Relativistic Star from Its Tidal Love Numbers](../Stellar-Reconstruction.pdf). All equation numbers refer to that manuscript. The audit covers 499 public theorems and lemmas. The count describes the library and gives no percentage of the manuscript.

## Theorem 1

Start with [SingleStar.lean](StellarReconstruction/SingleStar.lean). The main theorems take two backgrounds with the same mass, cosmological parameter, reference sphere and clock. Each has bounded matter density on compact depth intervals away from the finite set of interfaces. The measurements agree at distinct degrees at least two with divergent reciprocal sum. **The proof derives inverse uniqueness for these stars.** It requires no inverse string theorem, analyticity of the phases or relative ordering of their densities.

| Theorem in `SingleStar` | Starting data |
| --- | --- |
| `flat_modes` | Flat-space Love ratios, a common exterior expansion and the order-two equations with fixed-degree amplitude conditions |
| `flat` | The same ratios in exterior columns with their differentiability and signs supplied |
| `ads` | AdS limiting slopes with exterior continuations, at arbitrary positive mass and AdS length |
| `observations` | Exterior columns and measured coefficients at a common sphere |
| `samples` | The shared logarithmic slopes at the sampled spectral parameters |
| `even_tail` | Slopes at even degrees after discarding any finite initial segment |
| `continuum` | The response at all positive parameters |

All give `SingleStar.Conclusion`. It includes equality of the string densities at every finite point, a common inverse chart, both linear systems and the integral formula (26). [`Recovered`](StellarReconstruction/TheoremOne.lean) gives equality of the profiles, surface depths and radii. In areal radius the continuous fields agree through the center, the densities agree almost everywhere and their one-sided limits agree wherever both exist.

### Physical inputs and exterior measurements

- [`PhysicalRecovery.Star`](StellarReconstruction/PhysicalRecovery.lean) supplies the background phase equations, finite interfaces, the rate of the inward coordinate, regular center limits and the exterior mass, radius and clock. [`Surface`](StellarReconstruction/Reconstruction.lean) specifies the positive-pressure region. [`Represents`](StellarReconstruction/Areal.lean) relates the areal fields to the depth profiles and supplies the mass derivative law.
- [`InverseContinuum.BoundedEnergy`](StellarReconstruction/InverseContinuum.lean) asks for a uniform bound on $|E|=4\pi r^2 |\varepsilon|$ on each finite depth interval, excluding the interfaces themselves. The paper's bounded density assumption supplies this bound. The values assigned at the jumps do not enter.
- [`TidalMode.Physical`](StellarReconstruction/TidalMode.lean) gives the smooth perturbation and background equations in the radial variable, the one-sided jump law, the relation to the background coordinates and the leading behavior of the metric amplitude at the center. Lean derives continuity of the flux, the equations across the interfaces, the power of the regular solution in (22), positivity and decay.
- [`FlatData.Measured`](StellarReconstruction/FlatData.lean) gives the local expansion in two exterior modes and the quotient in (15). [`ModeEndpoints.modes`](StellarReconstruction/ModeEndpoints.lean) supplies the required signs and differentiability from the mode equations and their amplitude conditions. Lean excludes a purely decaying solution, differentiates the expansion and proves matching with the factor of two.
- [`AdSData.Measured`](StellarReconstruction/AdSData.lean) gives an exterior continuation satisfying (18) and the limiting slope. Integrability of the exterior coefficients and constancy of the Wronskian transfer equality of these limits to the reference sphere for any positive mass. No transfer matrix is assumed.

The theorem compares existing stars and their physical modes. The library takes the equilibrium equations and jump law as inputs. It does not derive them from Einstein's equations or construct the stellar mode families and radial charts from scratch.

### From the samples to the fields

1. [String](StellarReconstruction/String.lean) checks the phase reduction, interface flux, inward change of variable and exterior transfer identities. [Background](StellarReconstruction/Background.lean) extends the regular rates across finitely many interfaces and derives the string density asymptotic in (22).
2. [Volterra](StellarReconstruction/Volterra.lean), [Growing](StellarReconstruction/Growing.lean) and [Principal](StellarReconstruction/Principal.lean) construct a decaying solution for every positive parameter by a convergent series and reduction of order. [WeylSolution](StellarReconstruction/WeylSolution.lean) proves uniqueness of its boundary slope.
3. [`Uniqueness.samples_to_response`](StellarReconstruction/Uniqueness.lean) identifies the full response without using either direction of the string correspondence. An [energy identity](StellarReconstruction/Energy.lean) gives positivity of finite Pick matrices. [Schur reduction](StellarReconstruction/Schur.lean) and [interpolation](StellarReconstruction/Interpolate.lean) construct bounded holomorphic functions at a finite set of samples and an arbitrary test point. [Schwarz factorization](StellarReconstruction/DiskFactor.lean) bounds the discrepancy at that point. A nonzero discrepancy would uniformly bound the partial sums that [must diverge](StellarReconstruction/Sampling.lean). The finite-set argument is in [Direct](StellarReconstruction/Direct.lean). The even-degree case is explicit in `SingleStar.even_tail`.
4. [`TransferEnergy.inverse`](StellarReconstruction/TransferEnergy.lean) proves that equal responses give equal densities for regular strings with local control of the logarithmic derivative. The argument is detailed below.
5. [DepthChart](StellarReconstruction/DepthChart.lean) constructs the inverse depth coordinate. [Depth](StellarReconstruction/Depth.lean) derives a common forcing and initial data. [Geometry](StellarReconstruction/Geometry.lean), [Duhamel](StellarReconstruction/Duhamel.lean) and [Reconstruction](StellarReconstruction/Reconstruction.lean) prove the linear recovery and quadratures in Eqs. (24)–(28). [Areal](StellarReconstruction/Areal.lean) returns to physical radius and density traces.

### How the inverse step is proved

[InverseContinuum.controlled_star](StellarReconstruction/InverseContinuum.lean) derives $|f'| \le C f$ on each compact interval off finitely many interfaces. Each string has its own constant and interface set. [TransferSeries](StellarReconstruction/TransferSeries.lean) constructs entire solutions in the complex frequency $z$ by locally uniform convergence of a Volterra series. For the system $U'=zV$, $V'=zfU$, the two amplitude columns $A,B$ start from $(1,0)$ and $(0,1)$, respectively. Here $B$ denotes the sine column. The reconstruction in Section V uses the same letter for $1/(rN)$.

[TransferEnergy](StellarReconstruction/TransferEnergy.lean) estimates $f|U|^2+|V|^2$. Both amplitudes are bounded by $K\exp(|\mathrm{Re}\,z|t)$ at optical depth $t$. For real $k>0$ the combination $A-(\psi(k^2)/k)B$ is the normalized decaying solution. [InverseContinuum.decay_bound](StellarReconstruction/InverseContinuum.lean) bounds it by $K\exp(-kt)$.

Choose points $x,y$ of equal depth on the two strings. In the determinant

$$F(z)=A_f(x,z)B_g(y,z)-B_f(x,z)A_g(y,z)$$

the growing terms on the real axis cancel because the two responses agree. The energy estimate bounds the imaginary axis and gives exponential type in the plane. [InverseContinuum.same_coordinate](StellarReconstruction/InverseContinuum.lean) applies Phragmén–Lindelöf in each quadrant and Liouville's theorem. Thus $F$ is constant. Its derivative at zero is $y-x$, so the coordinates agree at every depth. Differentiating the equal depth integrals gives equality of the continuous string densities.

The manuscript uses the classical string correspondence in Section IV. The more abstract [`TheoremOne.single_star`](StellarReconstruction/TheoremOne.lean) still accepts [`StringInjectivity`](StellarReconstruction/Inverse.lean) for arbitrary regular strings. That hypothesis is absent from the [stellar proof](StellarReconstruction/SingleStar.lean). The formal argument uses the regularity of stellar matter and makes no claim to the full correspondence for general string measures.

### Recovery from any unbounded family of degrees

The separate `ordered` and `analytic` theorems in [FlatData](StellarReconstruction/FlatData.lean) and [AdSData](StellarReconstruction/AdSData.lean) allow a convergent reciprocal sum under stronger hypotheses.

[IntegralInverse](StellarReconstruction/IntegralInverse.lean) uses the second primitives

$$H_f(x) = \int_0^x (x-t) f(t)\,dt, \qquad H_g(x) = \int_0^x (x-t) g(t)\,dt.$$

The condition `OrderedPrimitives` requires either equality on the half-line or a finite interval $[0,b]$ on which one primitive dominates the other, strictly somewhere. No ordering is required after $b$. The twice-integrated Wronskian estimate uses convexity of the product of two positive decaying solutions. Strict separation would contradict matching slopes at arbitrarily large degrees. This proof needs neither interpolation nor the general inverse theorem.

[PhysicalRecovery.local_order](StellarReconstruction/PhysicalRecovery.lean) shows that right analytic extensions give one-sided ordering locally by factoring the difference at each point. [IntegralInverse.of_nonoscillatory](StellarReconstruction/IntegralInverse.lean) then gives the condition on the second primitives. The extensions can change across interfaces. Neither analyticity nor the ordering condition is assumed in the paper's general theorem. [InitialInterval](StellarReconstruction/InitialInterval.lean) gives a separate proof with a pointwise ordering condition.

**Connection to the printed proof.** [Bernstein](StellarReconstruction/Bernstein.lean), [Cayley](StellarReconstruction/Cayley.lean), [Blaschke](StellarReconstruction/Blaschke.lean) and [Spectral](StellarReconstruction/Spectral.lean) also verify discrete determination from a positive finite-measure representation of the response. This separate argument uses finite Schwarz estimates in place of Jensen's formula. The main formal theorem uses the energy proof above and needs no measure representation.

## Comparison and surface laws

| Paper result | Lean entry points | Inputs and scope |
| --- | --- | --- |
| Theorem 2, strict ordering | [TheoremTwo](StellarReconstruction/TheoremTwo.lean), [Comparison](StellarReconstruction/Comparison.lean), [ExteriorOrder](StellarReconstruction/ExteriorOrder.lean) | The regular center limits and the matched differential system give strict ordering at the surface. The Wronskian propagates it to every finite exterior sphere. In AdS, integrability and strict ordering at infinity hold at arbitrary positive mass on the physical exterior. The flat conclusion uses the signs and expansion of the exterior modes. |
| Horizon branch | [HorizonBranch](StellarReconstruction/HorizonBranch.lean) | For positive mass and spectral parameter and nonnegative cosmological coefficient, Lean constructs a positive exterior solution from the singular endpoint. It proves the quadratic zero of the amplitude, the limit $y/v \to 4$ and uniqueness at fixed normalized horizon flux. |
| Lemma 2 and the varying mass | [Horizon](StellarReconstruction/Horizon.lean), [VacuumSlope](StellarReconstruction/VacuumSlope.lean), [Matching](StellarReconstruction/Matching.lean) | Lean derives the horizon limits, slope positivity, commuted equation and signs. The varying-mass proof still assumes regular logarithmic derivatives of the Frobenius factor, the vacuum equations and the mixed partial derivative data. The matching proof uses the reduced variables. |
| Proposition 1, Eqs. (42)–(46) | [FluidLayer](StellarReconstruction/FluidLayer.lean), [Surface](StellarReconstruction/Surface.lean) | The background equations on the first smooth fluid layer give the coefficient estimate and positivity of the integrated density. Positive, absolutely continuous Riccati solutions give the relative error bound, including a density flat to all orders. |
| Theorem 3, AdS radius | [`Radii.ads`](StellarReconstruction/Radii.lean), [AdSTransport](StellarReconstruction/AdSTransport.lean) | Uses the physical depth (48), the reduced fluid layer and two positive Riccati flows with a common bounded exterior coefficient. The transport estimate and strict decrease of the integral with radius are proved. |
| Theorem 4, flat radius | [`ModeEndpoints.flat`](StellarReconstruction/ModeEndpoints.lean), [FlatMatching](StellarReconstruction/FlatMatching.lean) | Uses the order-two equations with fixed-degree amplitude conditions, the interior slope equations and modal matching. Lean derives positivity, derivative limits, the reversed Riccati flow, the last estimate in (54), the slope ratio, the factor in (53), the rate and inversion. |
| Surface exponent and coefficient | [RadiusLaws](StellarReconstruction/RadiusLaws.lean), [Surface](StellarReconstruction/Surface.lean), [FlatMatching](StellarReconstruction/FlatMatching.lean) | On a first layer where the scaled profile is a power times a continuous function, dominated convergence gives the gamma coefficient. The normalized observables recover the exponent and coefficient. |
| Common outer layer | [Attenuation](StellarReconstruction/Attenuation.lean), [SlopeBound](StellarReconstruction/SlopeBound.lean) | The equations hold almost everywhere. Positivity and bounded coefficients on a slightly longer interval give the uniform slope estimate and exponential attenuation across a shared fluid or vacuum layer. |

For Eq. (54), [`Legendre.estimate`](StellarReconstruction/Legendre.lean) bounds the normalized mode ratio between $1-14/[\alpha_R(2\ell+1)]$ and $1$. [ModeEndpoints](StellarReconstruction/ModeEndpoints.lean) starts with the mode equation in $x=\cosh\alpha$, the normalizations $P/x^\ell\to 1$ and $Q x^{\ell+1}\to 1$ at infinity, and a finite limit of $P/(x-1)$ at the horizon. The proof bypasses the intermediate Stirling calculation.

The statements concern exact mathematical data. The numerical integration and the entries in Table I are outside Lean.

## Check the proofs

Run these commands from this directory using Elan. The toolchain and Mathlib are pinned to `v4.35.0-rc3` in the project files.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

For an offline kernel replay with the pinned Lean installation and a trusted, matching Mathlib LTR3 cache, run `python3 -B replay.py` with Python 3.9 or later. The script accepts `--prefix` for the Lean installation and `--cache` for the archive directory, which defaults to `~/.cache/mathlib` unless `XDG_CACHE_HOME` is set. It requires an unambiguous archive for each dependency.

The script compiles the local modules in a temporary directory with warnings as errors, checks the declarations listed in [Audit.lean](Audit.lean) and replays the project with `leanchecker`. The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`.
