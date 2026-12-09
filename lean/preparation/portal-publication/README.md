# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Discrete parking on subcubic graphs (Higuita-Diaz–López–Roldán-Correa, Conjecture 5.2)

## Original statement

    Let \(G=(V,E)\) be a finite simple graph of maximum degree \(\Delta(G)\le 3\). In the sequential model, start with all vertices available. At each step choose an available vertex uniformly at random, occupy it, and remove it and its neighbors from the available set. Stop when no vertex is available. In the static model, choose a maximal independent set of \(G\) uniformly at random.
    
    Write \(N_G^{\mathrm{seq}}\) and \(N_G^{\mathrm{stat}}\) for the numbers of occupied vertices in the respective terminal configurations. Does \(N_G^{\mathrm{seq}}\) first-order stochastically dominate \(N_G^{\mathrm{stat}}\) for every such graph? Equivalently, does
    \[
    \Pr\bigl(N_G^{\mathrm{seq}}\le k\bigr)\le \Pr\bigl(N_G^{\mathrm{stat}}\le k\bigr)
    \]
    hold for every such graph and every integer \(k\ge 0\)?

## Source or original work

    Robinson Higuita-Diaz, Lykos López, and Alejandro Roldán-Correa, Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs, arXiv:2611.14718v2 (2026). §5.4, Conjecture 5.2 (printed p. 18). The models and the order are defined in §§2.1–2.2 (printed pp. 3–4).

## Definitions and assumptions

    The graph may be disconnected. A maximal independent set is maximal under inclusion. If the vertex set is empty, the terminal configuration is empty in both models.
