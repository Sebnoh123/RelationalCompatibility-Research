# Theorem guide and mathematical scope

## 1. Fixed-marginal capacity
For finitely many strictly positive normalized laws p_v on the natural numbers with unique strict maximum at 0 and shift domination p_v(a)p_v(b) ≤ p_v(0)p_v(a+b), the maximum number of pairwise orthogonal normalized joint pure states with both prescribed diagonal product marginals is floor(1/∏p_v(0)). Upper bound permits arbitrary joint coefficient matrices; lower bound constructs diagonal phase records. This applies to strictly increasing countable energies with nonincreasing successive gaps, positive inverse temperatures, and finite ground-shifted Boltzmann sums Z_v. Capacity is floor(∏Z_v). For k positive finite copies of E_n=E_* log(n+1), s=βE_*>1, it is floor(ζ(s)^k). See CollectiveCapacity.lean, GibbsCapacity.lean, CollectiveArithmeticCapacity.lean.

## 2. Interaction-restricted model
For N blocks with identical normalized countable law p and ground index o, g=p(o)∈(1/2,1), let x_v indicate an excited index. On one side of the canonical joint Schmidt product state, apply diagonal phase exp(iΦ), Φ=Σ_v α_v x_v+Σ_{uv∈E}θ_uv x_u x_v. The graph is finite and simple. Local phases are unrestricted, edge angles real, and the budget caps Σ_u|θ_uv^b−θ_uv^a|≤B for every vertex and pair of records. The two marginals are unchanged. The overlap groups the full countable spectrum exactly into a Bernoulli sector polynomial; this is not a truncation. See CountableProduct.lean, ArithmeticThermal.lean and SectorCapacity.lean.

For q=(1−g)/g and L=−log q, the polynomial is Σ_{x∈{0,1}^V}∏_v(q exp(iΔα_v))^{x_v}∏_{uv∈E} exp(iΔθ_uv x_u x_v). Its normalized overlap is g^N times this polynomial.

Set C=2 max_{0≤x≤L}(L−x)sinh x. Every finite allowed network has nonzero overlap at B≤C; for every B>C some finite tree has zero overlap. Equivalently a prescribed finite number M≥2 of pairwise orthogonal full-spectrum records is achievable on some finite graph iff B>C, by independent block constructions. This is not a fixed-size threshold. See Nonvanishing.lean and TreeRealization.lean.

For B≥0, maximum anchored codebook size R(N,B) satisfies 1≤R≤floor(g^(-N)), and is supermultiplicative under disjoint unions. Its limiting bits per vertex rate exists and is positive iff B>C. See InformationRate.lean. If x_* maximizes the variational expression, below and at C the overlap has the finite-size lower bound [g(1−exp(−x_*))]^N. See QuantitativeOverlap.lean.

## 3. Structural cost
For x_*+tanh x_*=L, put κ=cosh x_*/(2 sinh² x_*). Every cancelling graph at positive integer degree cap D satisfies (B−C)D>B/(1+κB/D)^2. The checked sharp degree sandwich under its explicit small-excess condition bounds the minimum positive degree cap at B=C+ε between C/ε plus bounded additive corrections; hence D_min=C/ε+O_g(1) analytically. See SharpDegree.lean and ResidualCertificate.lean. The checked finite witness theorem constructs a tree of branching d, angle t∈[0,π], maximum degree d+1, incident budget (d+1)t, and exact order Σ_{j=0}^n d^j. For η=d sin(t/2)−(C/2)cosh(L/d)>0 its depth n≤ceil(L(sinh L+1)/η). See TreeDepthBound.lean. This is not an optimal network order estimate.

## 4. Exact finite-degree criterion

Use the interaction-restricted model in Section 2. Write D for a nonnegative integer upper bound on the maximum graph degree, not average degree, and B≥0 for the per-vertex relative incident phase budget. All feasibility assertions are existential over finite allowed networks of unrestricted order; impossibility assertions are universal over them. The formal criterion concerns the partition polynomial, with the physical overlap correspondence supplied by the existing sector and countable-product identities.

- D=0: exact cancellation is impossible, regardless of B. See ExactDegree.degree_zero_nonvanishing.
- D=1: exact cancellation is feasible iff sinh² L ≤ sin(min(B,π)/2). Equality is allowed, and a single edge suffices. See ExactDegree.degree_one_iff and degree_one_witness.
- D≥2: write d=D−1 and M_d(L)=max_{0≤x≤L} sinh(x)sinh((L−x)/d). Exact cancellation is feasible iff M_d(L) < sin(min(B/D,π)/2). See ExactDegree.exact_cap_iff, degreeMaximum_attained and exact_degree_nonvanishing in ExactDegreeObstruction.lean.

For D≥2 and M_d(L)<1, the budget infimum is 2D arcsin(M_d(L)), not attained; if M_d(L)≥1 no budget suffices. These are analytical restatements of the checked criterion. The maximum occurs at an interior point satisfying tanh(x)=d tanh((L−x)/d), uniquely by the opposing strict monotonicity of the two sides. For D=2, M_1(L)=sinh²(L/2) (ExactDegree.degreeMaximum_one).

For t∈[0,π] and positive gap Δ=sin(t/2)−M_d(L), TreeWitness.exact_gap_tree constructs a finite rooted d-ary tree of depth n≤ceil(L(sinh L+1)/(dΔ)), degree cap D, incident budget Dt, and exact order Σ_{j=0}^n d^j. See ExactDegreeWitness.lean. This is not an optimal order estimate. Necessity uses a strict deletion invariant covering arbitrary induced subgraphs and intermediate phase assignments, so cycles cannot improve feasibility; they may improve finite-size efficiency, an open question.

Illustration: g=3/4, L=log 3. The unrestricted-degree budget infimum is approximately 0.63590246. Degree one is impossible. At degree caps 2, 3, 4, 10 and 100 the budget infima are approximately 1.35934764, 0.96902738, 0.85378243, 0.70710047 and 0.64232978, respectively; none is attained. These are illustrative numerical approximations, not interval certificates or specified-order witnesses. The budget is a relative phase budget in radians, not a direct energy or time cost.

## 5. Context and limits
The phase polynomial is a complex Ising partition function after x_v=(1+σ_v)/2, with imaginary pair couplings and constant negative real field plus arbitrary imaginary fields. Related zero-free methods and quantum-circuit amplitudes are established. The exact thresholds and sharp degree law are candidates for original contributions; this guide makes no priority claim. The precise parameter domain is purely imaginary pair couplings A_uv=iΔθ_uv/4 and fields H_v=−L/2+iΔα_v/2+iΣ_u Δθ_uv/4, up to a nonzero prefactor. Standard ferromagnetic Lee–Yang results assume positive real edge activities, whereas these edge activities may be general complex numbers of unit modulus. Related work on complex Ising zero-free regions and correlation-decay methods is relevant but not an exhaustive priority comparison. The fixed-marginal capacity concerns classical orthogonal labels, not arbitrary coherent superpositions. The zero-error threshold does not preclude approximate discrimination below it. An ideal balanced path-marker interferometer has visibility equal to marker overlap magnitude; applying these bounds to a marker of this form is an analytical application of standard quantum mechanics, not a universal model of measurement.

Selected related references (not an exhaustive originality review):
- Barvinok & Barvinok (2021), https://doi.org/10.1017/fms.2021.40
- Peters & Regts, https://doi.org/10.1112/jlms.12286
- Patel, Regts & Stam, https://arxiv.org/abs/2311.05574
- Modi et al. (2018), https://doi.org/10.1103/PhysRevLett.120.230501
- Li et al. (2019), https://doi.org/10.1103/PhysRevA.99.052343
- Mann & Bremner (2019), https://doi.org/10.22331/q-2019-07-11-162
- Englert (1996), https://doi.org/10.1103/PhysRevLett.77.2154

The Lean library is the authoritative formal statement. The asymptotic restatement and physical interpretation are analytical consequences, not separate formal theorems. No claim is made of independent peer review, experimental validation or a new universal physical law.
