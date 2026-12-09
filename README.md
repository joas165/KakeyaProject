# KakeyaProject

The current manuscript is KakeyaNinety182. Import `Kakeya.Ninety182Endpoint` for `Kakeya.Ninety182.logarithmic_norm_of_separated_directions_of_linear_shells`. In the project's unit-tube model, the theorem gives a conditional Lebesgue $L^p$ bound of order $(\ln N)^{1/p}$ with $p=n/(n-1)$, $n\ge3$, and $N\ge2$. [Manuscript](Tex-files/KakeyaNinety182.tex), [Ninety182Endpoint.lean](Kakeya/Ninety182Endpoint.lean)

Each dyadic level admits a finite cover by balls of radius $3\delta$, centered on the level, whose undilated $\delta$-balls are pairwise disjoint. The incidence sets count every original tube through each center. [Ninety182Vitali.lean](Kakeya/Ninety182Vitali.lean)

Step 7 additionally requires a Vitali cover at each level $q\ge2$ in which contributing neighbors in the same shell $[k\delta,(k+1)\delta)$ have mutual distances at least $ck\delta$. With this hypothesis, thin-annulus packing and the two-point incidence estimate give $P\lesssim qR\rho/\delta$ for $\rho=q^{-1/(n-1)}$. Step 8 uses Cauchy–Schwarz to bound the number $R$ of balls and obtains a uniform moment budget per level. [Ninety182ShellPacking.lean](Kakeya/Ninety182ShellPacking.lean), [Ninety182Shells.lean](Kakeya/Ninety182Shells.lean), [Ninety182Endpoint.lean](Kakeya/Ninety182Endpoint.lean)

## Earlier distance estimates

[Ninety146ShortDistance.lean](Kakeya/Ninety146ShortDistance.lean) proves the manuscript's short-distance cylinder count and its incidence-overlap bound as `short_distance_cylinder_count` and `short_distance_incidence_overlap`.

The conditional endpoint in [Ninety139Endpoint.lean](Kakeya/Ninety139Endpoint.lean) is `TubeFamily.logarithmic_squared_norm_bound_of_distance_split`. It uses cutoff separation, pairwise overlap and counting bounds, and a logarithmic budget on the regular retained pieces at the large dyadic levels. Applying this result unconditionally would require deriving these hypotheses for those pieces from the tube-family assumptions.

## Earlier endpoint

The conditional logarithmic endpoint from *KakeyaNinety125* is also available. At each large dyadic level, let $R$ be the regular retained labels and let $I_i$ be the original tubes incident to label $i$. Write $R_c$ for the labels with parent $c$.

```math
d(\ell)=\#\{i\in R:\ell\in I_i\}, \qquad
d_c(\ell)=\#\{i\in R_c:\ell\in I_i\}.
```

The hypothesis `TubeFamily.MaxDegreeApplication` assumes

```math
d(\ell)\le\max_{1\le c\le N} d_c(\ell)
```

for every original tube at levels with $q\ge 8$ and ball radius at most $1$. Thus whenever $k\le d(\ell)$ the maximum is at least $k$, and the remainder in the manuscript is empty.

A maximizing parent accounts for every label incident to $\ell$, since its incident labels form a subset of the global incident labels with equal cardinality. Consequently the global ordered tail at $i$ equals the ordered tail along the parent of $i$. The existing fixed-parent angular estimate then applies directly.

The endpoint proof uses this estimate to count the regular pieces, adds the exceptional-piece budget, and sums the dyadic mass bounds. For a tube family with parameter $A$, dimension $n=d+2\ge3$, $N\ge2$, and $p=n/(n-1)$, the conclusion is

```math
\left\|\sum_{\ell=1}^{N}\mathbf 1_{T_\ell^\delta}\right\|_{L^p}
\le C(n,A)(\log N)^{1/p}.
```

Lemma 4.9 and equation (8) are proved by `orderedTail_sum_eq_weighted_degrees`. The proof counts the ordered label pairs incident to each original tube and sums their multiplicity weights.

The degree comparison, remainder identity, tail equality and endpoint theorem are in [Ninety125MaxDegree.lean](Kakeya/Ninety125MaxDegree.lean). The branch endpoint is `TubeFamily.logarithmic_norm_bound_of_maxDegree`.

## Build and audit

The project pins Lean 4.35.0. Run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The [audit](Audit.lean) prints the axiom dependencies of the endpoints and the distance estimates.
